import Residual
namespace CommonTransfer
noncomputable section
-- Y is 9ρ−5, E already includes the negative terms.
theorem transfer {Y E A U L T K c : ℝ}
    (book : Y ≤ E+(A-U-T)/3+L/2) (loss : A-U ≤ c*K) :
    Y+(T-c*K)/3 ≤ E+L/2 := by linarith only [book,loss]

theorem analytic {Y E A U L T K : ℝ}
    (book : Y ≤ E+(A-U-T)/3+L/2)
    (loss : 4*(A-U) ≤ 3*K) (compare : 3*K ≤ 4*T) :
    Y ≤ E+L/2 := by linarith only [book,loss,compare]

theorem overlap {s m z k : ℝ} (hs : 0 < s) (hm : 0 ≤ m) (ord : m ≤ s)
    (one : s ≤ 1) (codeg : k ≤ m^2) (hz : z ≤ 167/1875*m^2) :
    z/s/2 ≤ ((3/2)*m^2/(s+m)-(1541/2500)*k)/3 := by
  have a : m^2/(2*s) ≤ m^2/(s+m) :=
    div_le_div_of_nonneg_left (sq_nonneg m) (by linarith) (by linarith)
  have b : m^2 ≤ m^2/s := by
    rw [le_div_iff₀ hs]
    exact mul_le_of_le_one_right (sq_nonneg m) one
  have u := div_le_div_of_nonneg_right hz hs.le
  rw [mul_div_assoc] at u ⊢
  rw [← div_div,div_right_comm] at a
  linarith only [a,b,codeg,u]

theorem regular {s m z k : ℝ} (hs : 0 < s) (hm : 0 ≤ m)
    (one : m ≤ 1) (codeg : k ≤ m^2) (hz : z ≤ 2209/3750*s*m) :
    (1541/2500)*k/3 + (z/s-m)/2 ≤ 0 := by
  have a : z/s ≤ 2209/3750*m := (div_le_iff₀ hs).mpr (by linarith)
  have b := mul_le_of_le_one_right hm one
  linarith only [a,b,codeg]

#print axioms transfer
#print axioms analytic
#print axioms overlap
#print axioms regular
end
end CommonTransfer
