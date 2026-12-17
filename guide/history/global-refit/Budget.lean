import Std
namespace GroupBudget
/- Homogeneous identities, checked for integer inputs after common scaling. -/
macro "normalizeInt" : tactic => `(tactic| (
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
    Int.mul_one, Int.one_mul, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc] at *
  try simp only [←Int.mul_assoc] at *
  omega))
theorem conflict : ∀ p q r s : Bool, (p && q && r && s) = false →
    r = true → s = true → p = false ∨ q = false := by decide
theorem unionDefect : ∀ a b c : Bool,
    ((if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0)
     - (if a || b || c then 1 else 0) : Int) * 3 ≥
    2 * ((if a && b then 1 else 0)+(if a && c then 1 else 0)+(if b && c then 1 else 0)) := by decide
theorem twoGroups (u t q : Int) :
    u*u*t*q*q-2*u*t*t*q+t*t*t = t*(u*q-t)*(u*q-t) := by normalizeInt
theorem oneGroup (r m d : Int) :
    9*r*(r-m)*(r-m) - 8*(3*r*r*(r-m)*d-2*r*r*r*d*d)
    = r*(4*r*d-3*(r-m))*(4*r*d-3*(r-m)) := by normalizeInt
theorem initial (r m : Int) :
    m*m*m-r*r*r - (3*m*r*r-3*r*r*r) = (m-r)*(m-r)*(m+2*r) := by normalizeInt
theorem halfStep (t r p m : Int) :
    6*m*t*t-6*t*t*t-6*t*t*(r+p)+3*t*t*t =
    3*t*t*(2*(m-r)-2*p-t) := by normalizeInt
theorem integral (x t : Int) :
    x*x-(x-t)*(x-t)=t*(2*x-t) := by normalizeInt
theorem square (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
theorem clipped (x t : Int) (ht : 0 ≤ t) :
    t * max 0 (2*x-t) ≤ max 0 x * max 0 x - max 0 (x-t) * max 0 (x-t) := by
  by_cases h : 2*x-t ≤ 0
  · rw [Int.max_eq_left h, Int.mul_zero, Int.max_eq_left (show x-t ≤ 0 by omega)]
    have hp := square (max 0 x)
    omega
  · rw [Int.max_eq_right (show 0 ≤ 2*x-t by omega), Int.max_eq_right (show 0 ≤ x by omega)]
    have hi := integral x t
    by_cases g : 0 ≤ x-t
    · rw [Int.max_eq_right g]; omega
    · rw [Int.max_eq_left (show x-t ≤ 0 by omega)]
      have hh := square (x-t)
      omega
def tail (r x : Int) : List Int → Int
 | [] => 0
 | t :: ts => t*t * max 0 (2*x-t) + tail r (x-t) ts
theorem arbitraryTail (r : Int) (hr : 0 ≤ r) (ts : List Int)
    (hs : ∀ t ∈ ts, 0 ≤ t ∧ t ≤ r) (x : Int) :
    tail r x ts ≤ r * (max 0 x * max 0 x) := by
  induction ts generalizing x with
  | nil => exact Int.mul_nonneg hr (square _)
  | cons t ts ih =>
    obtain ⟨ht,htr⟩ := hs t (by simp)
    have hrest := ih (fun z hz => hs z (by simp [hz])) (x-t)
    have a := Int.mul_le_mul_of_nonneg_left (clipped x t ht) hr
    have b := Int.mul_le_mul_of_nonneg_right htr
      (Int.mul_nonneg ht (show (0:Int) ≤ max 0 (2*x-t) by omega))
    simp only [Int.mul_sub, ← Int.mul_assoc] at a b
    simp only [tail, ← Int.mul_assoc] at hrest ⊢
    omega
theorem different (f g h : Int) :
    g-(1-f)*(1-h)=f*g+(1-f)*(g+h-1) := by normalizeInt
theorem clearance (r m : Int) :
    (m-r)*(m-r)*(m+2*r)-3*r*(m-r)*(m-r) = (m-r)*(m-r)*(m-r) := by normalizeInt
theorem sum3 (a b c r x y z : Int)
    (ha : a ≤ 3 + y - x) (hb : b ≤ 3 + z - y) (hc : c ≤ 3 + x - z)
    (h : r ≤ 6) : a+b+c+r ≤ 15 := by omega
#print axioms conflict
#print axioms unionDefect
#print axioms twoGroups
#print axioms oneGroup
#print axioms initial
#print axioms arbitraryTail
#print axioms different
#print axioms clearance
#print axioms sum3
end GroupBudget
namespace GroupBudget
theorem trim (r l : Int) :
   r*r-4*l*(r-l)=(r-2*l)*(r-2*l) := by normalizeInt
theorem meanSquare (S B D : Int) :
   9*S*S-4*D=9*S*(S-2*B)+2*(9*B*S-2*D) := by normalizeInt
theorem power (v t : Int) :
    27*v*v*v-9*v*t*t+2*t*t*t = (t-3*v)*(t-3*v)*(2*t+3*v) := by normalizeInt
#print axioms trim
#print axioms meanSquare
#print axioms power
end GroupBudget
