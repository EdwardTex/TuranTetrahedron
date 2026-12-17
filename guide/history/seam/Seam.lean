import Std
namespace Seam

private theorem sq (x : Int) : 0 ≤ x*x := by
  rcases Int.le_total 0 x with z|z
  · exact Int.mul_nonneg z z
  · exact Int.mul_nonneg_of_nonpos_of_nonpos z z

-- The two other labels pay for the one positive deviation.
theorem three (x y z : Int) (hs : x+y+z=0) :
    3*x*x ≤ 2*(x*x+y*y+z*z) := by
  have h := sq (y-z)
  have e : x = -y-z := by omega
  subst x
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.neg_mul,
    Int.mul_neg, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc] at *
  simp only [← Int.mul_assoc] at *
  omega

-- P(u,v) obtained by writing m=(u+3v)/(3(u+v)).
theorem cap (u v : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ u*u*u*u - 6*u*u*u*v - 12*u*u*v*v + 198*u*v*v*v + 171*v*v*v*v := by
  have h := sq (u*u-3*u*v-12*v*v)
  have r := sq (u*v)
  have s := sq (v*v)
  have t := Int.mul_nonneg (Int.mul_nonneg hu hv) (sq v)
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_comm,
    Int.mul_left_comm, Int.mul_assoc] at *
  simp only [← Int.mul_assoc] at *
  omega

-- H=1-sum z_i^2, X=lambda*tau, V=lambda^2*d (common denominators cleared).
theorem pay (X V H b : Int) (hp : 0 ≤ H) (hv : 0 ≤ V)
    (hx : 4*X*X ≤ 3*H*V) :
    96*b*X - 64*V ≤ 27*H*b*b := by
  by_cases ht : H = 0
  · subst H
    have e : X=0 := by
      apply Classical.byContradiction
      intro h
      have q : 0 < X*X := by
        rcases Int.lt_or_gt_of_ne h with hn|hn
        · exact Int.mul_pos_of_neg_of_neg hn hn
        · exact Int.mul_pos hn hn
      simp only [Int.mul_zero, Int.zero_mul, Int.mul_assoc] at *
      omega
    subst X
    simp
    omega
  · have hh : 0 < H := by omega
    have s := sq (16*X-9*H*b)
    apply Classical.byContradiction
    intro h
    have t := Int.mul_pos hh (show 0 < 96*b*X-64*V-27*H*b*b by omega)
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_comm,
      Int.mul_left_comm, Int.mul_assoc] at *
    simp only [← Int.mul_assoc] at *
    omega

-- For this linear combination all terms have already been multiplied by
-- their probability weights. A,B,C represent lambda^2,lambda*b,b^2 times
-- the centered densities. U,V,R,T denote lambda^2*eta_y, lambda*b*eta_y,
-- lambda*b*eta_z, b^2*eta_z. E=lambda*b*d, F=b^2*tau, W=b^2*sum z_i^2.
theorem combine (p A B C L U V R T E F W J : Int)
    (ha : 3*A ≤ -3*L+2*U)
    (hb : 9*B = 6*V+2*R-E)
    (hc : 3*C ≤ F+2*T-W)
    (hs : p = A+2*B+C)
    (hq : 96*F-64*E ≤ 27*J) :
    288*(p+L)+96*W ≤ 192*U+384*V+128*R+192*T+27*J := by omega

theorem threshold (p L b : Int) (hp : 0 < p)
    (hs : 32*(p+L) ≤ 3*b) : 32*L < 3*b := by omega
#print axioms three
#print axioms cap
#print axioms pay
#print axioms combine
#print axioms threshold
end Seam

namespace Latin
-- The three terms a,b,c are colour masses times the corresponding
-- squared deviations, w is the centered Latin sum, and t bounds its
-- absolute value by a weighted two-norm product.
theorem absorb (a b c w t : Int) (ha : 0 ≤ a)
    (ht : -t ≤ w) (hs : 2*t ≤ b+c) :
    0 ≤ 3*(a+b+c)+6*w := by omega

-- Strict gap of the transport threshold in the deletion family.
theorem transport (n : Int) (hn : 0 < n) :
    13*n*n-36*n < 13*n*n-27*n+9 := by omega
#print axioms absorb
#print axioms transport
end Latin
