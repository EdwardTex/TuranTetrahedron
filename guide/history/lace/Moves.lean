import Base
namespace Lace.Moves
abbrev T := Fin 3
def neg (p : T) : T := -p
def arc (i j k p q : T) : Bool :=
  let a := i-k
  let b := j-k
  if a == 0 then
    if b == 0 then p == 1 || q == 1
    else if b == 1 then p == 0 else p == 1
  else if b == 0 then
    if a == 1 then q == 0 else q == 1
  else a == 2 || b == 2
theorem table : ∀ a b c d p q r s : T,
    (arc a b c p r && arc a b d q s && arc c d a (neg p) (neg q) &&
     arc c d b (neg r) (neg s)) =
    (a==b && b==c && c==d && p==s && p==neg q && q==r && p != 0) := by
  native_decide
theorem col {x z s r u w : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hs : 0 ≤ s)
    (hi : s ≤ 1) (hu : 0 ≤ u) (hw : w^2 ≤ u^2*s^2) :
    -x^3*u^2+2*x^2*z*w-x*z^2*(2*s+r^2) ≤
     -x*(x*u-z*s)^2-x*z^2*(s+r^2) := by
  have h : w ≤ u*s := by
    apply le_of_not_gt
    intro v
    have g := mul_nonneg hu hs
    linarith only [hw,mul_pos (sub_pos.mpr v) (show 0 < w+u*s by linarith)]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ x^2*z by positivity),
    mul_nonneg (show 0 ≤ x*z^2 by positivity) (mul_nonneg hs (sub_nonneg.mpr hi))]
#print axioms table
#print axioms col
