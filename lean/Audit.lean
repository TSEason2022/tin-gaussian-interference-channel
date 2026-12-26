import Lean
import TIN

/-!
Audit every theorem in the imported project, including auxiliary declarations.
Use the defining module recorded in the environment, not the spelling of a
namespace. A failed audit is a Lean error. The outputs use one JSON value per line.
-/

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut total := 0
  for modName in env.header.moduleNames do
    unless (`TIN).isPrefixOf modName do continue
    let some idx := env.getModuleIdx? modName | throwError "missing module {modName}"
    let modData := env.header.moduleData[idx.toNat]!
    IO.println ("TIN_MODULE " ++ modName.toString)
    for ci in modData.constants do
      let n := ci.name
      if let .axiomInfo _ := ci then throwError "local axiom {n}"
      let some actual := env.getModuleIdxFor? n | throwError "missing owner for {n}"
      if actual != idx then
        -- Two downstream modules can generate the very same equation lemma.
        -- Accept only identical generated declarations from this project.
        let owner := env.header.moduleNames[actual.toNat]!
        let some canonical := env.find? n | throwError "missing canonical declaration {n}"
        unless ci.isTheorem && canonical.isTheorem && ci.type == canonical.type &&
            ci.value? == canonical.value? && (`TIN).isPrefixOf owner &&
            (n.toString.contains ".eq_" || n.toString.endsWith ".congr_simp") do
          throwError "nonidentical duplicate {n} in {modName}, owner {owner}"
        IO.println s!"TIN_SHARED {n} {modName} {owner}"
        continue
      let axs ← collectAxioms n
      for ax in axs do
        unless allowed.contains ax do throwError "disallowed axiom {ax} in {n}"
      unless ci.isTheorem do continue
      let publicName := (`TIN).isPrefixOf n && !n.isInternal
      let sig ← if publicName then
          Lean.Elab.Command.liftTermElabM do
            return (← Meta.ppExpr ci.type).pretty 100
        else pure ""
      let record := Json.mkObj [("module", toJson modName.toString), ("name", toJson n.toString),
        ("public", toJson publicName), ("axioms", toJson (axs.map Name.toString)),
        ("type", toJson sig)]
      IO.println ("TIN_THEOREM " ++ record.compress)
      total := total + 1
  if total = 0 then throwError "no TIN theorems found"
  IO.println s!"TIN_AUDITED {total}"
