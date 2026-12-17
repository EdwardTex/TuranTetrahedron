import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace Discrete
-- All codegrees, degrees and intersection counts are integers.
lemma round (m t : ℤ) : 0 ≤ (m-t)*(m-t-1) := by
  rcases le_or_gt m t with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)
lemma pay {m x y s p q : ℤ} (hx : 0 < x) (hy : 0 < y)
    (sx : s < x) (sy : s < y) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (bound : m*(m-1) ≤ p+q) :
    2*m*x*y ≤ (x+y-s)*x*y + p*y + q*x := by
  rcases le_total x y with h|h
  · have z : 2*m*y ≤ (y+1)*y + p+q := by linarith [round m y]
    have j := mul_le_mul_of_nonneg_right z hx.le
    have k := mul_le_mul_of_nonneg_right (show y+1 ≤ x+y-s by omega) (mul_nonneg hx.le hy.le)
    linarith [mul_le_mul_of_nonneg_left h hp]
  · have z : 2*m*x ≤ (x+1)*x + p+q := by linarith [round m x]
    have j := mul_le_mul_of_nonneg_right z hy.le
    have k := mul_le_mul_of_nonneg_right (show x+1 ≤ x+y-s by omega) (mul_nonneg hx.le hy.le)
    linarith [mul_le_mul_of_nonneg_left h hq]

-- Local contribution to the exact deficit identity. U is a hyperedge on
-- three distinct vertices in A, the three missing-pair indicators are i,j,k.
lemma triple (u i j k : ℤ) (hi : i=0 ∨ i=1) (hj : j=0 ∨ j=1)
    (hk : k=0 ∨ k=1) (hu : u ≤ 1) (hit : u ≤ i+j+k) :
    u ≤ i+j+k-i*j-i*k-j*k+i*j*k := by
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> rcases hk with rfl|rfl <;>
    simp at * <;> omega
-- W is the number of unordered wedges, T the triangle count.
lemma pivot {h g d e r a w t : ℤ}
    (internal : h ≤ (a-2)*e-w+t)
    (conflicts : 2*g ≤ 2*(a-1)*r + 2*e+2*w-3*t+2*d) :
    2*(h+g-d)+t ≤ 2*(a-1)*(e+r) := by linarith
-- K is e(H) minus the cyclic construction and the three exceptional types.
lemma combine {a b c H G L P Q R D T K : ℤ}
    (hb : 0 < b) (hc : 0 < c)
    (mu : b*(2*(H+G-D))+T ≤ 2*(a-1)*(P+R))
    (nu : c*L ≤ (b-2)*Q)
    (eq : K = H+G-D-P-R+L-Q) :
    2*b*c*K + 2*c*(b+1-a)*(P+R) + 2*b*(c+2-b)*Q + c*T ≤ 0 := by
  have t := mul_le_mul_of_nonneg_left mu hc.le
  have s := mul_le_mul_of_nonneg_left nu hb.le
  rw [eq]; linarith
#print axioms pay
#print axioms pivot
#print axioms combine
end Discrete

namespace Discrete
-- U counts missed internal triples touching at least one missing pair.
lemma matchingCount {a e u m : ℤ}
    (ha : 0 < a) (he : 0 ≤ e)
    (low : e*(e-2*a+3) ≤ 2*m) (high : m ≤ 3*a*u) :
    e^2 ≤ 6*a*(e+u) := by
  linarith [mul_nonneg ha.le he]
-- A scalar version of the edit estimate for the balanced case.
lemma edits {P R Q L n : ℤ}
    (loss : 2*P^2 + 6*R^2 + 16*Q^2 ≤ 12*n^3*L) :
    (2*(2*P+R+Q))^2 ≤ 107*n^3*L := by
  nlinarith [sq_nonneg (P-6*R), sq_nonneg (P-16*Q),
    sq_nonneg (3*R-8*Q)]
#print axioms matchingCount
#print axioms edits
end Discrete

namespace Sharp
-- 0 = A minus S, 1 = B, 2 = C, 3 = S. Sorted codes.
def e (x y z : Nat) : Bool :=
  match x,y,z with
  | 0,0,1 | 1,3,3 | 1,1,2 | 0,2,2 | 0,1,2 | 1,2,3 | 0,0,3 | 0,2,3 => true
  | _,_,_ => false
theorem free : ∀ x y z t : Fin 4, x ≤ y → y ≤ z → z ≤ t →
    ¬ (e x y z ∧ e x y t ∧ e x z t ∧ e y z t) := by decide +kernel
theorem cost (q s : ℤ) :
    s * (q*(q-1) - (q-s)*(q-s-1)) = s^2*(2*q-s-1) := by ring
#print axioms free
end Sharp
