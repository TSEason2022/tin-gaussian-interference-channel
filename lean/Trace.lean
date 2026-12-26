import Lean
import TIN

/-!
# Direct dependencies of TIN declarations

Run with `lake env lean -j1 Trace.lean`. Each line of standard output is a
JSON object with name, module, kind and deps. Each dependency records its
name, module and three flags indicating a type reference, a value reference
(including proofs and opaque bodies), or an inductive's constructor.
Constructor links follow Lean's axiom traversal. This graph can have cycles.

Use the canonical imported module index for both ends of every edge.
Internal declarations appear alongside public ones. Restrict the graph to
edges from TIN into TIN, Letters or Six. This is a dependency trace, not an
audit of the axioms of the omitted libraries.
-/

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut total := 0
  for modName in env.header.moduleNames do
    unless (`TIN).isPrefixOf modName do continue
    let some idx := env.getModuleIdx? modName | throwError "missing module {modName}"
    for ci in env.header.moduleData[idx.toNat]!.constants do
      let some owner := env.getModuleIdxFor? ci.name | throwError "missing owner for {ci.name}"
      -- A generated equation lemma may occur identically in multiple imports.
      unless owner == idx do continue
      let kind := match ci with
        | .axiomInfo _ => "axiom"
        | .defnInfo _ => "def"
        | .thmInfo _ => "theorem"
        | .opaqueInfo _ => "opaque"
        | .quotInfo _ => "quotient"
        | .inductInfo _ => "inductive"
        | .ctorInfo _ => "constructor"
        | .recInfo _ => "recursor"
      let inType := ci.type.getUsedConstantsAsSet
      let inValue : NameSet := match ci.value? (allowOpaque := true) with
        | some v => v.getUsedConstantsAsSet
        | none => {}
      let ctors : NameSet := match ci with
        | .inductInfo v => .ofList v.ctors
        | _ => {}
      let mut deps := #[]
      for n in inType ++ inValue ++ ctors do
        let some j := env.getModuleIdxFor? n | throwError "missing owner for {n} in {ci.name}"
        let target := env.header.moduleNames[j.toNat]!
        unless (`TIN).isPrefixOf target || (`Letters).isPrefixOf target ||
            (`Six).isPrefixOf target do continue
        deps := deps.push <| Json.mkObj [
          ("name", toJson n.toString), ("module", toJson target.toString),
          ("type", toJson (inType.contains n)), ("value", toJson (inValue.contains n)),
          ("constructor", toJson (ctors.contains n))]
      let record := Json.mkObj [
        ("name", toJson ci.name.toString), ("module", toJson modName.toString),
        ("kind", toJson kind), ("deps", toJson deps)]
      IO.println record.compress
      total := total + 1
  if total = 0 then throwError "no TIN declarations found"
