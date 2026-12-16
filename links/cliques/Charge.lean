import Arrows
namespace CliqueCharge
open Budget Finset
noncomputable section
set_option maxHeartbeats 1800000

-- The numerical statements use ordered edge mass.
def price (q m s : ℝ) := 3*q*(m-s) - 2/3*q*(m-q) + 5/9*(m-q)^2
def envelope (q m : ℝ) := m^2/2 + 2*m*q - 37/8*q^2

theorem endpoints (δ z a b c d : ℝ) (lo : 1/5 ≤ δ) (hi : δ ≤ 1/4)
    (ca : 0 ≤ c) (da : 0 ≤ d)
    (u : z + a/4 - b + c ≤ 3/4)
    (l : z + a/5 - b + d ≤ 143/200) :
    z + δ*a - b ≤ 23/40 + 7/10*δ := by
  linarith only [mul_nonneg (sub_nonneg.mpr lo) (show 0 ≤ 3/4-z-a/4+b by linarith),
    mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 143/200-z-a/5+b by linarith)]

theorem fourDegrees (a b c d q m : ℝ) (z : a+b+c+d ≤ 2*m+4*q) :
    a ≤ m/2+q ∨ b ≤ m/2+q ∨ c ≤ m/2+q ∨ d ≤ m/2+q := by
  by_contra! h
  linarith

theorem derivative (m q e t d : ℝ) (ht : 0 < t) (low : d ≤ m/2+q) :
    e-envelope q m - t^2/2 ≤ e-2*t*d-envelope q (m-t) := by
  unfold envelope
  linarith [mul_nonneg ht.le (sub_nonneg.mpr low)]

theorem noFour (q m : ℝ) (hq : 0 ≤ q) (big : 5*q ≤ m) :
    m*(m+q)/2 ≤ envelope q m := by
  unfold envelope
  linarith [mul_nonneg hq (sub_nonneg.mpr big),sq_nonneg q]

theorem medium (q m s : ℝ) (l : 4*q ≤ m) (h : m ≤ 5*q) (hs : s ≤ q) :
    23/40*m^2 + 7/10*q*m ≤ price q m s := by
  have pq : 0 ≤ q := by linarith
  unfold price
  linarith [mul_nonneg pq (sub_nonneg.mpr hs),mul_nonneg (sub_nonneg.mpr l)
    (show 0 ≤ 160*q-7*m by linarith),mul_nonneg pq (sub_nonneg.mpr l)]

theorem large (q m s : ℝ) (hq : 0 ≤ q) (hs : s ≤ q) :
    envelope q m + q^2/8 ≤ price q m s := by
  unfold envelope price
  linarith [sq_nonneg (m-7*q),mul_nonneg hq (sub_nonneg.mpr hs)]

theorem smallSet (q m s : ℝ) (hq : 0 ≤ q) (hm : 0 ≤ m)
    (le : m ≤ 4*q) (sm : 4*s ≤ m) :
    3/4*m^2 ≤ price q m s := by
  unfold price
  linarith [mul_nonneg hq (sub_nonneg.mpr sm),
    mul_nonneg (sub_nonneg.mpr le) (show 0 ≤ 7*m+11*q by linarith)]

theorem largeSet (q m s : ℝ) (ha : 0 ≤ s) (hs : s ≤ q)
    (hm : s ≤ m) (sm : m ≤ 4*s) :
    2*s*(m-s)+2/3*(m-s)^2 ≤ price q m s := by
  unfold price
  linarith [mul_nonneg (sub_nonneg.mpr hs)
    (show 0 ≤ 11*q-5*s+11*(m-s) by linarith),
    mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr sm)]

theorem restore (q m s e b k δ : ℝ)
    (support : e - k*(2*m-k) ≤ price q (m-k) s)
    (cross : q*(m-k-s) ≤ b+δ) :
    2/9*(2*q+m-1) + 4/9*(2*q+m-1)^2 ≤
      (3*b-e) + 2/3*(q-1/3) + (3*(q-1/3)^2 + (m-1/3)^2) +
      3*δ + 8/9*(m+2*q)*k := by
  unfold price at *
  linarith [sq_nonneg k]

variable {V : Type} [Fintype V] (w : V → ℝ)
theorem combine (D : V → V → Budget.Dir) (H : V → V → V → Bool)
    (hw : ∑ i, w i = 1) (pos : ∀ i, 0 ≤ w i)
    (sym : ∀ x y, D y x = Budget.rev (D x y)) (cyc : ∀ x y z, H x y z = H y z x)
    (E : V → ℝ)
    (localBound : ∀ x, 2/9*(2*q w D x+s w D x-1) + 4/9*(2*q w D x+s w D x-1)^2 ≤
      row w D H x + 2/3*(q w D x-1/3) +
      (3*(q w D x-1/3)^2+(s w D x-1/3)^2) + E x) :
    tri w (fun x y z => ind (H x y z)) + 4/9*avg w (fun x => (2*q w D x+s w D x-1)^2)
      ≤ 5/9 + avg w E := by
  have h' := mono w pos (fun x => show
     2/9*(2*q w D x+s w D x+(-1)) + 4/9*(2*q w D x+s w D x-1)^2 ≤
     row w D H x + 2/3*(q w D x+(-(1/3))) +
     (3*(q w D x-1/3)^2+(s w D x-1/3)^2) + E x from localBound x)
  simp only [Budget.add w,scale w,const w hw] at h'
  have K := compensation w D H hw pos sym cyc
  simp only [Budget.add w,scale w] at K
  linarith [mass w D sym hw]

theorem six :
    let q : ℝ := 1
    let m : ℝ := 13/2
    let e : ℝ := 78*55/12^2
    e - price q m q = 11/72 := by unfold price; norm_num
#print axioms endpoints
#print axioms medium
#print axioms restore
#print axioms combine
#print axioms six
end
end CliqueCharge

namespace CliqueCharge
theorem seven : (91:ℝ)*66 - price 14 91 13 = 1393/9 := by
  unfold price
  norm_num
#print axioms fourDegrees
#print axioms derivative
#print axioms noFour
#print axioms large
#print axioms largeSet
#print axioms smallSet
#print axioms seven
end CliqueCharge
