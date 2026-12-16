import Compare
open SixStep
theorem sixStepCheck :
    bases.length = 8132 ∧ candidates.length = 39962 ∧
    summary = #[0,39959,2,1] := by native_decide
#print axioms sixStepCheck
