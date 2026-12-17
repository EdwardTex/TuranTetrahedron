import FiniteGap
namespace Orbit
noncomputable section
set_option maxHeartbeats 1500000

theorem stationary {a b va vb x y F : ℝ}
    (ha : 2*a=2*va+vb+4*y+2*x) (hb : 2*b=2*vb+va+4*x+2*y)
    (val : F=va+vb+2*x+2*y) (dx : 0 ≤ x) (dy : 0 ≤ y) :
    2*(a+b)=3*F ∧ a ≤ F-vb/2 ∧ b ≤ F-va/2 ∧ 4*(b+y)=4*F-2*va := by
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

-- The threshold w can be chosen after the opposite side is measured.
theorem row {w t d m r W : ℝ} (ww : 0 ≤ W) (wm : W ≤ m)
    (rev : r = m+d-t) :
    4*(w*W-W*r) ≤ max (w+t-d) 0 ^2 := by
  have h := le_max_left (w+t-d) (0:ℝ)
  linarith only [congrArg (fun a : ℝ => W*a) rev,
     mul_le_mul_of_nonneg_left h ww, mul_le_mul_of_nonneg_left wm ww,
     sq_nonneg (max (w+t-d) 0-2*W)]

theorem pivot {t w T V W C D I O h F : ℝ}
    (wt : 0 ≤ w) (w1 : w ≤ 1) (cn : 0 ≤ C)
    (lower : t-I-C ≤ W)
    (upper : 4*w*W ≤ 4*(O+D)+T)
    (station : (1-t)^2+2*(C+O)=2*(h-I))
    (sum : 4*(h+D)=4*F-2*V)
    (i : 0 ≤ I) :
    2+2*t^2-4*(1-w)*t ≤ 4*F-2*V+T := by
  linarith only [mul_le_mul_of_nonneg_left lower wt,upper,station,sum,
    mul_nonneg (sub_nonneg.mpr w1) (add_nonneg i cn)]

theorem shifted {z d : ℝ} (h : 0 ≤ z) :
    max (1+z-d) 0 ^2 ≤ max (1-d) 0 ^2+
      z*(max (1-d) 0 + max (1+z-d) 0) := by
  rcases le_total d 1 with a|a
  · rw [max_eq_left (by linarith : 0 ≤ 1-d),max_eq_left (by linarith : 0 ≤ 1+z-d)]
    exact le_of_eq (by ring)
  rw [max_eq_right (by linarith : 1-d ≤ 0)]
  rcases le_total d (1+z) with b|b
  · rw [max_eq_left (by linarith : 0 ≤ 1+z-d)]
    linarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
  rw [max_eq_right (by linarith : 1+z-d ≤ 0)]
  simp

theorem gap {t N VA HA HB s M R T F : ℝ} (n : 1 ≤ N)
    (p : 2+2*t^2-4*(1-(N-t))*t ≤ 4*F-2*VA+T)
    (r : R ≤ N+s*(N-M)-HB)
    (upper : T ≤ VA+(N-1)*(HA+R)) :
    2-2*t^2+4*t*(N-1) ≤ 4*F-VA+(N-1)*(HA+N+s*(N-M)-HB) := by
  linarith only [p,upper,mul_le_mul_of_nonneg_left r (sub_nonneg.mpr n)]

theorem cross {a b m n t s h : ℝ}
    (e : a*b ≤ a+t*(a-m)+b+s*(b-n)-h) :
    (m-1)*(n-1)+(a-1-s)*(b-1-t) ≤ 1-h+(1+t-n)*(1+s-m) := by
  linarith

theorem dualCost {x d k : ℝ} (a : 0 ≤ x) :
    4*k*x ≤ 4*x*(x+d)+max (k-d) 0 ^2 := by
  linarith only [mul_le_mul_of_nonneg_left (le_max_left (k-d) (0:ℝ)) a,
    sq_nonneg (2*x-max (k-d) 0)]

theorem totalD {a b x y P Q s t : ℕ}
    (p : a+P+2*s+t ≤ y) (q : b+Q+2*t+s ≤ x) :
    3*(s+t)+P+Q+a+b ≤ x+y ∧ s+t+a+P ≤ y ∧ s+t+b+Q ≤ x := by omega

theorem tail {x : ℝ} (hx : 7 ≤ x) :
    (x-2)^3/4+2*(x-1)^2 < 54/125*(x-1/2)^3-x^2/4 := by
  have a := pow_nonneg (sub_nonneg.mpr hx) 3
  nlinarith only [a,sq_nonneg (x-7),hx]

theorem finiteConclusion {M T e p n K L : ℝ}
    (bound : 6*(M-T) ≤ 3*(e-p)-119/100*n*K-44/100*n*L+4*(K+L))
    (ke : K=0) (le : L=0) (gap : e ≤ p) : M ≤ T := by
  rw [ke,le] at bound
  linarith

#print axioms stationary
#print axioms row
#print axioms pivot
#print axioms shifted
#print axioms gap
#print axioms cross
#print axioms dualCost
#print axioms totalD
#print axioms tail
#print axioms finiteConclusion
end
end Orbit
