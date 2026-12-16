import Four
theorem parameters : Four.params = true := by native_decide
theorem sweep : (List.range 32).all Four.block = true := by native_decide
#print axioms parameters
#print axioms sweep
theorem boundary : Four.three = true := by native_decide
#print axioms boundary
