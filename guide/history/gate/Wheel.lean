import Std
namespace Wheel
-- 72 times the margin of the binary form at the boundary.
def binary (a b : Int) : Int :=
  let s := a+b
  40*s*s*s-216*a*a*b-27*(a*(a-b)*(a-b)+b*b*b)-9*s*(a*a+b*b)+3*s*s*s

def q (f : Int → Int) (i j k : Int) : Int :=
  binary (i+j+k) (12-i-j-k) - binary (i+j) (8-i-j)
  - binary (i+k) (8-i-k) - binary (j+k) (8-j-k) + f i + f j + f k

def check : Bool :=
  let f := fun i => binary i (4-i)
  ([0,1,2,3] : List Int).all fun r =>
    let c := [r,r+1]
    c.all fun i => c.all fun j => c.all fun k => decide (0 < q f i j k)
theorem boundary : check = true := by decide +kernel

private theorem sq (x : Int) : 0 ≤ x*x := by
  rcases Int.le_total 0 x with z|z
  · exact Int.mul_nonneg z z
  · exact Int.mul_nonneg_of_nonpos_of_nonpos z z

-- Used when a > 2*b.
theorem profit (a b t u : Int) :
    4*((a-2*b)*u*t-t*t) ≤ (a-2*b)*(a-2*b)*u*u := by
  have h := sq ((a-2*b)*u-2*t)
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_comm,
    Int.mul_left_comm, Int.mul_assoc, Int.mul_one, Int.one_mul] at *
  simp only [← Int.mul_assoc] at *
  omega

-- y_0,...,y_5 are the deviations from the uniform distribution
-- within even and odd positions separately. Adjacent sums control the norm.
theorem spectral (a b c d e f : Int)
    (ha : a+c+e=0) (hb : b+d+f=0) :
    (a+b)*(a+b)+(b+c)*(b+c)+(c+d)*(c+d)+(d+e)*(d+e)+
    (e+f)*(e+f)+(f+a)*(f+a) ≥ a*a+b*b+c*c+d*d+e*e+f*f := by
  have x := sq (a-d)
  have y := sq (b-e)
  have z := sq (c-f)
  have he : e = -(a+c) := by omega
  have hf : f = -(b+d) := by omega
  subst e
  subst f
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_comm,
    Int.mul_left_comm, Int.mul_assoc, Int.mul_neg, Int.neg_mul] at *
  omega
#print axioms boundary
#print axioms profit
#print axioms spectral
end Wheel
