import Std
namespace Fork

theorem discrIdentity (E F W K : Int) :
    4*E*(E*W*W-F*W+K)=(2*E*W-F)*(2*E*W-F)+(4*E*K-F*F) := by
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,
   Int.mul_left_comm,Int.mul_assoc]
  simp only [←Int.mul_assoc]
  omega

theorem discr (E F W K : Int) (he : 0 < E) (h : F*F ≤ 4*E*K) :
    0 ≤ E*W*W-F*W+K := by
  have sq : 0 ≤ (2*E*W-F)*(2*E*W-F) := by
    cases Int.le_total 0 (2*E*W-F) with
    | inl hp => exact Int.mul_nonneg hp hp
    | inr hn => exact Int.mul_nonneg_of_nonpos_of_nonpos hn hn
  have eq := discrIdentity E F W K
  apply Classical.byContradiction
  intro bad
  have neg := Int.mul_neg_of_pos_of_neg (show 0 < 4*E by omega)
    (show E*W*W-F*W+K < 0 by omega)
  omega

theorem exception (x y z : Int) :
   2*x*y+2*x*z-x*x-y*y-z*z = 2*y*z-(x-y-z)*(x-y-z) := by
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,
   Int.mul_left_comm,Int.mul_assoc]
  simp only [←Int.mul_assoc]
  omega

theorem send (s t u : Int) (hs : s ≤ 1) (ht : t ≤ 1) (hu : u ≤ 1)
    (hex : 2 < s+t+u) : s=1 ∧ t=1 ∧ u=1 ∧ s+t+u=3 := by omega

theorem receive (a b c r s t m : Int) (hm : m ≤ 3)
    (h : 2*m ≤ r+s+t) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : a ≤ 1 ∧ (r > 0 → a ≤ -1)) (hb : b ≤ 1 ∧ (s > 0 → b ≤ -1))
    (hc : c ≤ 1 ∧ (t > 0 → c ≤ -1))
    (h1 : r ≤ 3) (h2 : s ≤ 3) (h3 : t ≤ 3)
    (hn : 0 < r+s+t) : a+b+c+m ≤ 2 := by omega

theorem payment (outflow inflow cost gain : Int)
    (h : gain+inflow ≤ cost+outflow) (c : outflow = inflow) :
    gain ≤ cost := by omega

#print axioms discr
#print axioms exception
#print axioms send
#print axioms receive
#print axioms payment
end Fork
