import Lean.CoreM
import Lean.Replay
import Lean.Meta.Eqns
import Lean.Util.Sorry

/-!
# Joint kernel replay for a built TIN import closure (Lean 4.36)

    LEAN_NUM_THREADS=1 LEAN_ABORT_ON_PANIC=1 lake env lean -j1 --run Replay.lean TIN

Arguments are exact root module names. Only reachable modules are included.
The running process never imports a target as an environment dependency.
It reads target objects as data, loads the union of external imports once,
then calls the same kernel replay operation used by LeanChecker. Success
requires exit status zero AND the final REPLAY_OK line.

This checks the built objects against the installed kernel and external
libraries. Independently check source/build provenance, closure coverage
and transitive axiom dependencies. No compiler IR is replayed.
-/

open Lean

namespace JointReplay

def target (m : Name) : Bool :=
  (`TIN).isPrefixOf m || (`Six).isPrefixOf m || (`Letters).isPrefixOf m

private def targetDecl (n : Name) : Bool :=
  target n || (`_private.TIN).isPrefixOf n || (`_private.Six).isPrefixOf n ||
    (`_private.Letters).isPrefixOf n || (isPrivateName n && target (privateToUserName n))

private def reject {α : Type} (msg : String) : IO α :=
  throw (IO.userError s!"REPLAY_FAILED {msg}")

/-- Read the complete, most private part of the object. Lean's module
system writes three linked parts. Never fall back to a public signature. -/
private def readTarget (m : Name) : IO ModuleData := do
  let file ← findOLean m
  unless ← file.pathExists do reject s!"missing object for {m} at {file}"
  let server := OLeanLevel.server.adjustFileName file
  let priv := OLeanLevel.private.adjustFileName file
  let hasServer ← server.pathExists
  let hasPrivate ← priv.pathExists
  unless hasServer == hasPrivate do reject s!"incomplete object parts for {m}"
  let parts ← readModuleDataParts (if hasPrivate then #[file, server, priv] else #[file])
  let some (hdr, _) := parts[0]? | reject s!"missing header in {m}"
  let some (data, _) := parts.back? | reject s!"missing declarations in {m}"
  unless hdr.isModule == hasPrivate && hdr.imports == data.imports do
    reject s!"inconsistent module parts for {m}"
  unless data.constNames.size == data.constants.size do
    reject s!"inconsistent declaration count in {m}"
  return data

private structure Plan where
  active : NameSet := {}
  done : NameSet := {}
  order : Array (Name × ModuleData) := #[]
  external : Array Import := #[]
  deriving Inhabited

/-- DFS gives dependency-first module records. Preserve import flags on
the external frontier and reject dependencies outside the project boundary. -/
private partial def visit (m : Name) : StateRefT Plan IO Unit := do
  if (← get).done.contains m then return
  if (← get).active.contains m then reject s!"cyclic module dependency at {m}"
  modify fun s => { s with active := s.active.insert m }
  let data ← readTarget m
  for imp in data.imports do
    if target imp.module then
      visit imp.module
    else
      unless (`Mathlib).isPrefixOf imp.module || (`Init).isPrefixOf imp.module do
        reject s!"unexpected external import {imp} in {m}"
      unless (← get).external.contains imp do
        modify fun s => { s with external := s.external.push imp }
  modify fun s => { s with
    active := s.active.erase m
    done := s.done.insert m
    order := s.order.push (m, data) }

/-- BEq Expr ignores binder names and annotations. For duplicate theorems,
also compare the complete structural type and proof. -/
private def sameGenerated (a b : ConstantInfo) : Bool := Id.run do
  let .thmInfo x := a | return false
  let .thmInfo y := b | return false
  let .str _ suffix := x.name | return false
  return (Lean.Meta.isEqnLikeSuffix suffix || suffix == "congr_simp") &&
    x == y && x.type.equal y.type && x.value.equal y.value

/-- The compiler emits partial recursion helpers and unsafe constructor
tags for code generation. These are absent from the logical environment.
Only companions with a matching safe definition in this very object qualify. -/
private def codegenOnly (data : ModuleData) (ci : ConstantInfo) : Bool := Id.run do
  let .defnInfo d := ci | return false
  let .str parent suffix := d.name | return false
  unless d.all == [d.name] do return false
  match suffix, d.safety with
  | "_unsafe_rec", .partial => pure ()
  | "_impl", .unsafe =>
    let .str ind "ctorIdx" := parent | return false
    let some (.inductInfo _) := data.constants.find? (·.name == ind) | return false
    unless d.value.getUsedConstantsAsSet.contains `getObjTagNat do return false
  | _, _ => return false
  let some (.defnInfo defn) := data.constants.find? (·.name == parent) | return false
  return defn.safety == .safe && defn.levelParams == d.levelParams && defn.type.equal d.type

private def ensureBase (base : Environment) : IO Unit := do
  unless base.header.trustLevel == 0 do reject "unexpected base trust level"
  for m in base.header.moduleNames do
    if target m then reject s!"target module in base {m}"
  for (n, _) in base.constants do
    if targetDecl n then reject s!"target declaration in base {n}"
  IO.println s!"REPLAY_BASE modules={base.header.moduleNames.size} targets=0 trustLevel=0"

/-- Read dependencies directly from the reconstructed kernel environment.
This traversal does not use the imported axiom extension cache. -/
private partial def rawAxioms (k : Lean.Kernel.Environment) (roots : Array Name) : IO Unit := do
  let mut todo := roots
  let mut seen : Std.HashSet Name := {}
  let mut axs : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := k.find? n | reject s!"missing dependency {n}"
    if let .axiomInfo _ := ci then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        reject s!"unexpected axiom {n}"
      axs := axs.insert n
    for m in ci.getUsedConstantsAsSet do
      unless seen.contains m do todo := todo.push m
  IO.println s!"REPLAY_TRAVERSAL roots={roots.size} visited={seen.size}"
  for ax in axs do IO.println s!"REPLAY_AXIOM {ax}"

private def run (plan : Plan) (base : Environment) : IO Unit := do
  ensureBase base
  let kernel := base.toKernelEnv
  let mut entries : Std.HashMap Name ConstantInfo := {}
  let mut owners : Std.HashMap Name Name := {}
  let mut excluded : Std.HashSet Name := {}
  let mut raw := 0
  let mut shared := 0
  let mut theorems := 0
  for (m, data) in plan.order do
    let before := entries.size
    let previous := theorems
    let skipped := excluded.size
    let prior := shared
    for n in data.constNames, ci in data.constants do
      raw := raw + 1
      unless n == ci.name do reject s!"name mismatch {m} {n} {ci.name}"
      if let .axiomInfo _ := ci then reject s!"local axiom {m} {n}"
      if let .quotInfo _ := ci then reject s!"unexpected quotient primitive {m} {n}"
      if ci.type.hasSorry || ((ci.value? (allowOpaque := true)).any Expr.hasSorry) then
        reject s!"direct use of sorryAx in {m} {n}"
      if (kernel.find? n).isSome then reject s!"base collision {m} {n}"
      if excluded.contains n then reject s!"code generation collision {m} {n}"
      if ci.isUnsafe || ci.isPartial then
        unless codegenOnly data ci && !entries.contains n do
          reject s!"unreplayable declaration {m} {n}"
        excluded := excluded.insert n
        IO.println s!"REPLAY_CODEGEN {m} {n}"
        continue
      if let some old := entries[n]? then
        let some orig := owners[n]? | reject s!"unknown duplicate owner for {n}"
        unless orig != m && sameGenerated old ci do
          reject s!"unapproved duplicate {n} from {orig} and {m}"
        shared := shared + 1
        IO.println s!"REPLAY_SHARED {n} {orig} {m}"
      else
        owners := owners.insert n m
        entries := entries.insert n ci
        if ci.isTheorem then theorems := theorems + 1
    IO.println s!"REPLAY_MODULE {m} raw={data.constants.size} unique={entries.size-before} theorems={theorems-previous} shared={shared-prior} codegen={excluded.size-skipped}"
  unless entries.size > 0 && raw == entries.size + shared + excluded.size do reject "inconsistent or empty plan"
  let totals := s!"modules={plan.order.size} raw={raw} shared={shared} unique={entries.size} theorems={theorems} codegen={excluded.size}"
  IO.println s!"REPLAY_BEGIN {totals}"
  (← IO.getStdout).flush
  -- Lean.Replay schedules the full declaration graph, including mutually
  -- inductive blocks. It also checks regenerated constructors and recursors.
  let checked ← kernel.replay entries
  let mut matched := 0
  for (n, ci) in entries do
    let some observed := checked.find? n | reject s!"not replayed {n}"
    unless observed == ci do reject s!"changed declaration {n}"
    matched := matched + 1
  for n in excluded do
    if (checked.find? n).isSome then reject s!"excluded name leaked into kernel {n}"
  unless matched == entries.size do reject "incomplete result"
  rawAxioms checked entries.keysArray
  IO.println s!"REPLAY_OK {totals} matched={matched}"
  (← IO.getStdout).flush

def check (args : List String) : IO Unit := do
  unless (← IO.getEnv "LEAN_ABORT_ON_PANIC") == some "1" do
    reject "set LEAN_ABORT_ON_PANIC=1 before launching Lean"
  initSearchPath (← findSysroot)
  if args.isEmpty then reject "supply one or more exact module names under TIN, Six or Letters"
  let roots := args.map String.toName
  for m in roots do
    unless target m do reject s!"invalid target {m}"
    IO.println s!"REPLAY_ROOT {m}"
  let (_, plan) ← (roots.forM visit).run {}
  if plan.external.isEmpty then reject "missing external dependencies"
  for imp in plan.external do IO.println s!"REPLAY_IMPORT {imp.module} meta={imp.isMeta} all={imp.importAll} exported={imp.isExported}"
  -- Use the private import level as in LeanChecker. Nothing from plan.order
  -- is passed to either importModulesCore or finalizeImport.
  let (_, s) ← importModulesCore plan.external |>.run
  let base ← finalizeImport s plan.external {} 0 false false (isModule := true)
  run plan base

end JointReplay

def main (args : List String) : IO UInt32 := do
  try
    JointReplay.check args
    return 0
  catch ex =>
    (← IO.getStdout).flush
    IO.eprintln s!"REPLAY_ERROR {ex}"
    return 1
