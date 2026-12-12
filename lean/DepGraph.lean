-- Our measurement (not part of the proof): full dependency graph of the project constants, split into
-- statement (type) dependencies and proof/body (value) dependencies. One line per constant, ids instead of names.
import Main
open Lean Elab Command Meta

def projModG (n : Name) : Bool := let r := n.getRoot; r == `Lib || r == `New || r == `Main || r == `Statements

set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut ids : Std.HashMap Name Nat := {}
  let mut cs : Array (Name × ConstantInfo × Name) := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := mods[idx.toNat]!
    if !projModG m then continue
    ids := ids.insert n cs.size
    cs := cs.push (n, ci, m)
  let enc (s : NameSet) : String := Id.run do
    let mut out := ""
    for d in s do if let some i := ids[d]? then out := out ++ toString i ++ " "
    return out
  for (n, ci, m) in cs do
    let kind := match ci with
      | .thmInfo _ => "thm" | .defnInfo _ => "def" | .inductInfo _ => "ind" | .ctorInfo _ => "ctor"
      | .recInfo _ => "rec" | .opaqueInfo _ => "opaque" | .axiomInfo _ => "axiom" | .quotInfo _ => "quot"
    let mut tdeps := ci.type.getUsedConstantsAsSet
    let mut vdeps : NameSet := {}
    if let some v := ci.value? (allowOpaque := true) then vdeps := v.getUsedConstantsAsSet
    match ci with
    | .inductInfo v => for c in v.ctors do tdeps := tdeps.insert c
    | .ctorInfo v => tdeps := tdeps.insert v.induct
    | _ => pure ()
    let r ← findDeclarationRanges? n
    let (l0, l1) := match r with | some r => (r.range.pos.line, r.range.endPos.line) | none => (0, 0)
    let isStruct := isStructure env n
    let isCls := isClass env n
    let isInst ← isInstance n
    let isProp ← (try isProp ci.type catch _ => pure false)
    IO.println s!"{ids[n]!}\t{n}\t{kind}\t{m}\t{l0}\t{l1}\t{n.isInternalDetail}\t{isStruct}\t{isCls}\t{isInst}\t{isProp}\t{enc tdeps}\t{enc vdeps}"
