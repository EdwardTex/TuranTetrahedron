import GeneralizedFDF
import Lean.Util.CollectAxioms

/-! Audit every safe declaration in the imported project modules. Share the visited set
across declarations so common dependencies in Mathlib are traversed only once. -/
open Lean

run_cmd do
  let env ← getEnv
  let mut state : CollectAxioms.State := {}
  let mut count := 0
  for h : i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]
    if (`GeneralizedFDF).isPrefixOf mod then
      let names := (env.header.moduleData[i]!.constants.filter (fun c => !c.isUnsafe)).map (·.name)
      logInfo m!"{mod} ({names.size} safe declarations)"
      count := count + names.size
      for n in names do
        state := ((CollectAxioms.collect n).run env).run state |>.2
  if count == 0 then throwError "No project declarations found"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in state.axioms do
    unless allowed.contains n do throwError "Unexpected axiom {n}"
  logInfo m!"{count} safe declarations checked. Axioms {state.axioms}"

#print axioms Pivot.Board.compensation
#print axioms Pivot.Board.two_heavy
#print axioms GeneralizedFDF.Model.counting
#print axioms GeneralizedFDF.Model.budget_with_gap
#print axioms GeneralizedFDF.Model.envelope
#print axioms GeneralizedFDF.Model.budget
#print axioms GeneralizedFDF.Model.dense
#print axioms GeneralizedFDF.Model.multipartite_bound
#print axioms GeneralizedFDF.Model.Parts.heavy
#print axioms GeneralizedFDF.Model.centered_envelope
#print axioms GeneralizedFDF.Model.sparse
#print axioms GeneralizedFDF.Model.loss_suffices
#print axioms GeneralizedFDF.Model.necessary
#print axioms GeneralizedFDF.sharp
#print axioms GeneralizedFDF.Model.support_density
#print axioms GeneralizedFDF.Model.multipartite_support
#print axioms GeneralizedFDF.Model.zero_gap_bound
#print axioms GeneralizedFDF.Model.counterexample_constraints
#print axioms GeneralizedFDF.separation
#print axioms GeneralizedFDF.Pictures.first
#print axioms GeneralizedFDF.Pictures.second
#print axioms GeneralizedFDF.Pictures.third
#print axioms GeneralizedFDF.Pictures.samples
#print axioms GeneralizedFDF.Pictures.squareBreakdown
#print axioms GeneralizedFDF.Pictures.fractions
#print GeneralizedFDF.Conjecture
