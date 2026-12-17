import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ChainLink
set_option maxHeartbeats 2000000

-- Merge two nonadjacent old vertices of the same class. The score can
-- include a linear penalty for every lost rainbow triangle.
theorem merge (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a*x+b*y ≤ (a+b)*x ∨ a*x+b*y ≤ (a+b)*y := by
  rcases le_total x y with h|h
  · right; linarith [mul_le_mul_of_nonneg_left h ha]
  · left; linarith [mul_le_mul_of_nonneg_left h hb]

theorem rounding (z : ℤ) : z ≤ z^2 := by
  by_cases h : z ≤ 0
  · exact h.trans (sq_nonneg z)
  · have h1 : 1 ≤ z := by omega
    nlinarith

-- L = n² + sum of squares in a class - twice its cross-edge count.
theorem broken (n m p u s e : ℤ)
    (mass : n-m-u ≤ s-m^2-u^2) (edges : e ≤ (n-p)*m+p*u) :
    2*n*p-p^2-2*p*u+u^2+p-u ≤ n^2+s-2*e := by
  linarith [rounding (m-(n-p))]

theorem third (n p v b s e : ℤ)
    (mass : n-p-b ≤ s-p^2-b^2) (edges : e ≤ (n-v)*p+v*b) :
    (n-p)^2+n-p+2*v*p-v^2-v ≤ n^2+s-2*e := by
  linarith [rounding (b-v)]

def low (n p u : ℤ) := 2*n*p-p^2-2*p*u+u^2+p-u
theorem chain (n p u v : ℤ) (hp : 1 ≤ p) (hn : p ≤ n)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (du : 2*u ≤ n) (dv : 2*v ≤ n) :
    n^2+n ≤ low n p u + low n u v + ((n-p)^2+n-p+2*v*p-v^2-v) := by
  unfold low
  by_cases h : u+1 ≤ p
  · linarith [mul_nonneg hu (sub_nonneg.mpr hn),
      mul_nonneg hv (sub_nonneg.mpr h)]
  · have a : 0 ≤ n-p-v := by omega
    linarith [mul_nonneg hu a, mul_nonneg hv (sub_nonneg.mpr hp)]

theorem skip (n m p u s e : ℤ)
    (mass : n-m-u ≤ s-m^2-u^2) (edges : e ≤ (n-p)*m+p*u) :
    (n-m)^2+n-m+2*p*m-p^2-p ≤ n^2+s-2*e := by
  linarith [rounding (u-p)]

def box (n a b c : ℤ) :=
  n*(n+1)-(n+1)*(a+b+c)+a*b+b*c+c*a

theorem reduce (n a b c : ℤ) (l : 1 ≤ a) (h : a ≤ n-1)
    (f : 0 ≤ box n 1 b c) (g : 0 ≤ box n (n-1) b c) :
    0 ≤ box n a b c := by
  unfold box at *
  rcases le_total (b+c) (n+1) with hc|hc
  · linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hc)]
  · linarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr hc)]

theorem cube (n a b c : ℤ) (al : 1 ≤ a) (au : a ≤ n-1)
    (bl : 1 ≤ b) (bu : b ≤ n-1) (cl : 1 ≤ c) (cu : c ≤ n-1) :
    0 ≤ box n a b c := by
  have cyc : ∀ x y z, box n x y z = box n y z x := by
    intros; unfold box; ring
  have nn : 2 ≤ n := by omega
  have q := rounding (n-2)
  apply reduce n a b c al au
  all_goals rw [cyc]; apply reduce n b _ _ bl bu
  all_goals rw [cyc]; apply reduce n c _ _ cl cu
  all_goals unfold box; nlinarith

theorem threeSkips (n a b c : ℤ) (g : 0 ≤ box n a b c) :
    n^2+n ≤ ((n-a)^2+n-a+2*b*a-b^2-b) +
             ((n-b)^2+n-b+2*c*b-c^2-c) +
             ((n-c)^2+n-c+2*a*c-a^2-a) := by
  unfold box at g
  linarith

theorem rainbow (x y z k : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hk : 0 < k) (eq : k^2 = 2*k+1) :
    1 ≤ (1-x)^2+(1-y)^2+(1-z)^2 + k*x*y*z := by
  by_cases h : 2 ≤ k*z
  · linarith [sq_nonneg (1-x-y),sq_nonneg (1-z),
      mul_le_mul_of_nonneg_right h (mul_nonneg hx hy)]
  · have pos : 0 < 2+k*z := by linarith [mul_nonneg hk.le hz]
    have r : k*(2*k-4+(2-2*k)*z+k*z^2) = (k*z-k+1)^2 := by
      linarith
    have r' : 0 ≤ 2*k-4+(2-2*k)*z+k*z^2 :=
      nonneg_of_mul_nonneg_right (r.symm ▸ sq_nonneg (k*z-k+1)) hk
    have xy : 0 ≤ 2-k*z := by linarith
    apply le_of_mul_le_mul_left _ pos
    linarith [mul_nonneg hz r',sq_nonneg ((2+k*z)*(x+y)-4),
      mul_nonneg (mul_nonneg pos.le xy) (sq_nonneg (x-y))]

theorem constant : 0 < 1+Real.sqrt 2 ∧
    (1+Real.sqrt 2)^2=2*(1+Real.sqrt 2)+1 ∧ 1+Real.sqrt 2 < 5/2 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hh := Real.sqrt_nonneg 2
  constructor
  · linarith
  constructor
  · linarith
  · nlinarith

theorem correction (x y z : ℝ)
    (hx : 0 ≤ x) (ax : x ≤ 1) (ay : y ≤ 1) (az : z ≤ 1) :
    x+y+z-2 ≤ x*y*z := by
  linarith [mul_nonneg (sub_nonneg.mpr ax) (sub_nonneg.mpr ay),
    mul_nonneg (mul_nonneg hx (sub_nonneg.mpr ay)) (sub_nonneg.mpr az),
    mul_nonneg (sub_nonneg.mpr ax) (sub_nonneg.mpr az)]

theorem combine (x y z k n : ℝ) (hn : 0 ≤ n)
    (first : 1 ≤ (1-x)^2+(1-y)^2+(1-z)^2+k*x*y*z)
    (second : x+y+z-2 ≤ x*y*z) :
    n^2+n ≤ (n^2*((1-x)^2+(1-y)^2+(1-z)^2)+n*(3-x-y-z)) +
      (k*n^2+n)*x*y*z := by
  linarith [mul_le_mul_of_nonneg_left first (sq_nonneg n),mul_le_mul_of_nonneg_left second hn]

end ChainLink
#print axioms ChainLink.merge
#print axioms ChainLink.rounding
#print axioms ChainLink.broken
#print axioms ChainLink.third
#print axioms ChainLink.chain
#print axioms ChainLink.skip
#print axioms ChainLink.reduce
#print axioms ChainLink.cube
#print axioms ChainLink.threeSkips
#print axioms ChainLink.rainbow
#print axioms ChainLink.constant
#print axioms ChainLink.correction
#print axioms ChainLink.combine

namespace ChainLink
set_option maxHeartbeats 1000000

theorem price (m k L M : ℝ) (hk : k < 3)
    (hM : 0 ≤ M) (h : 2*m^2*L ≤ (5*m^2-m)*m^2+(k*m+1)*M)
    (hm' : 2 ≤ m) : 2*(L-M) ≤ 5*m^2-m := by
  have q : k*m+1 ≤ 2*m^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 3-k by linarith) (show 0 ≤ m by linarith)]
  apply le_of_mul_le_mul_left _ (show 0 < m^2 by nlinarith)
  linarith [mul_le_mul_of_nonneg_right q hM]

-- r = XOR mass / remaining mass, d = fraction of missing rainbow words.
theorem imperfect (r d k base link two P : ℝ)
    (hr : 0 ≤ r) (hu : r ≤ 1/3) (hd : 1/6 ≤ d) (hk : k < 5/2)
    (hv : base = 5/9-2*d/9) (hl : link ≤ 5/9+k*d/9)
    (he : two ≤ 1/2+r/3) (hp : (1+r)^2*P = base+2*r*link+r^2*two) :
    P < 5/9 := by
  have b : k*r < 5/6 := by
    by_cases h : r=0
    · rw [h]; norm_num
    · linarith [mul_lt_mul_of_pos_right hk (lt_of_le_of_ne hr (Ne.symm h))]
  have prod : 1/36 < d*(1-k*r) := by nlinarith
  have top : r^2*(two-5/9) ≤ 1/162 := by
    have h : two-5/9 ≤ 1/18 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg r)]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (1+r))
  linarith [mul_le_mul_of_nonneg_left hl hr]

theorem intact (r link two one P : ℝ)
    (hr : 0 < r) (hu : r < 1) (hl : link ≤ 5/9)
    (he : 2*r*two+r^2*one ≤ r+2*r^2/3)
    (hp : (1+r)^2*P = link+2*r*two+r^2*one) :
    P < 5/9 := by
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (1+r))
  nlinarith [mul_pos hr (sub_pos.mpr hu)]

theorem twoSlots (r a b p X Z : ℝ) (hr : 0 ≤ r)
    (ha : a ≤ 1) (hb : b ≤ 1) (hp : p^2 ≤ 1)
    (hx : 2*X = a+r*p^2) (hz : 2*Z=b) :
    (2*X+Z)/3 ≤ 1/2+r/3 ∧
    2*r*((2*X+Z)/3)+r^2*((1-p^2)/2) ≤ r+2*r^2/3 := by
  constructor
  · linarith [mul_le_mul_of_nonneg_left hp hr]
  · linarith [congrArg (fun z : ℝ => r*z) hx,
      congrArg (fun z : ℝ => r*z) hz, mul_le_mul_of_nonneg_left ha hr,
      mul_le_mul_of_nonneg_left hb hr, mul_le_mul_of_nonneg_left hp (sq_nonneg r)]

theorem balanced (x y z : ℝ)
    (cond : x^2+y^2+z^2 ≤ x*y+y*z+z*x) : x=y ∧ y=z := by
  have g : (x-y)^2+(y-z)^2+(z-x)^2 ≤ 0 := by linarith
  constructor <;> nlinarith [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]

end ChainLink
#print axioms ChainLink.price
#print axioms ChainLink.imperfect
#print axioms ChainLink.intact
#print axioms ChainLink.twoSlots
#print axioms ChainLink.balanced

namespace ChainLink
theorem ordinary (n p s e : ℤ) (mass : n-p ≤ s-p^2) (edges : e ≤ n*p) :
    (n-p)^2+n-p ≤ n^2+s-2*e := by linarith

theorem closeOne (n p u v : ℤ) (hn : 0 ≤ n) (hu : 0 ≤ u)
    (hp : p ≤ n) (hv : v ≤ n) :
    n*(n^2+n) ≤ n*(low n p u + low n u v + ((n-p)^2+n-p)) + 2*p*u*v := by
  unfold low
  linarith [mul_nonneg hu (mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hv)),
    mul_le_mul_of_nonneg_left (rounding v) hn]

theorem closeTwo (n p u v : ℤ) (hn : 0 ≤ n) (hu : 0 ≤ u)
    (hp : p ≤ n) (hv : v ≤ n) :
    n*(n^2+n) ≤ n*(low n p u + ((n-v)^2+n-v) + ((n-p)^2+n-p)) + 2*p*u*v := by
  unfold low
  linarith [mul_nonneg hu (mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hv)),
    mul_le_mul_of_nonneg_left (rounding (u-(n-v))) hn]
end ChainLink
#print axioms ChainLink.ordinary
#print axioms ChainLink.closeOne
#print axioms ChainLink.closeTwo
