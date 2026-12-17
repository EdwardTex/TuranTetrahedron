import Std
namespace Gate
private theorem sq (x : Int) : 0 ≤ x*x := by
  rcases Int.le_total 0 x with z|z
  · exact Int.mul_nonneg z z
  · exact Int.mul_nonneg_of_nonpos_of_nonpos z z
-- For three link nonedge indicators, inclusion-exclusion gives 3t-3s+w.
theorem link (h t s w q : Int)
    (hh : h ≤ 3*t-3*s+w) (hw : w ≤ s) (hs : q ≤ s) :
    h ≤ 3*t-2*q := by omega

-- x,y,z are the three masses minus their mean.
theorem balance (x y z r s t : Int) :
    x*x + y*y + z*z - 2*((x-y)*r+(y-z)*s+(z-x)*t)+2*(r*r+s*s+t*t)
    = (x-r+t)*(x-r+t)+(y-s+r)*(y-s+r)+(z-t+s)*(z-t+s)
      +2*(r*s+s*t+t*r) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_comm,
    Int.mul_left_comm, Int.mul_assoc]
  simp only [← Int.mul_assoc]
  omega

theorem slot (a b t h : Int) (hh : h ≤ 3*a*t-2*t*t) :
    h-(a+2*b)*t ≤ 2*(a-b)*t-2*t*t := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_comm,
    Int.mul_left_comm, Int.mul_assoc] at *
  simp only [← Int.mul_assoc] at *
  omega

-- Triangle of pairs: loss from a single orientation using the
-- tangent to 2e-e^2 at u. Probabilities cleared by a common scale.
theorem tangent (e u n : Int) :
    2*n*e-e*e ≤ 2*(n-u)*e+u*u := by
  have h := sq (e-u)
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_comm,
    Int.mul_left_comm, Int.mul_assoc] at *
  simp only [← Int.mul_assoc] at *
  omega

theorem result (p a gain rev err r s t : Int)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (he : 3*p + err + 2*(r*s+s*t+t*r) ≤ 3*a + rev)
    (hg : rev ≤ err+gain) (h0 : gain ≤ 0) : p < a := by
  have h := Int.mul_pos hr hs
  have j := Int.mul_pos hs ht
  have k := Int.mul_pos ht hr
  omega

#print axioms link
#print axioms balance
#print axioms slot
#print axioms tangent
#print axioms result
end Gate
