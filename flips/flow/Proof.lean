import Sweep
theorem checked : Marked.run 32 = true ∧ Marked.faces.length = 132 ∧ Marked.edges.length = 66 := by native_decide
#print axioms checked
