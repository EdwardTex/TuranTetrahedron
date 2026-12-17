import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace Transport
set_option maxHeartbeats 2000000

lemma row {s : ℝ} : 16*(s-4) ≤ s^2 := by nlinarith [sq_nonneg (s-8)]

lemma weight {z s t : ℝ} (_hs : 4 ≤ s) (ht : t ≤ 4) (hp : 0 ≤ z) :
    (s-4)*z ≤ (s-t)*z := mul_le_mul_of_nonneg_right (by linarith) hp

-- Cost not covered by counting directed incidences is absorbed by rows of high degree.
lemma low {I L A B C R H : ℝ}
    (hi : I ≤ A+B+2*C)
    (hl : A+B+C+R ≤ L)
    (hc : C ≤ 2*H) (hh : 4*H ≤ R) :
    I+2*H ≤ L := by linarith

lemma block {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) : x*y ≤ x := by nlinarith

lemma energy (f g c : ℝ) : 2*f-f^2-2*c*f*g ≤ 1-2*c*g+c^2*g^2 := by
  linarith only [sq_nonneg (f+c*g-1)]

lemma skipped {f g : ℝ} (hf : 2 ≤ f) : 2*f-f^2 ≤ 1-2*g+g^2 := by
  nlinarith [sq_nonneg (g-1)]

lemma rank {s m n r : ℝ} (_hr : r ≤ 1) (hn : n = min m s) :
    2*(1-r)*s-(s-m)^2 ≤ (1-r)^2 + 2*(1-r)*n := by
  rw [hn]
  rcases le_total m s with h|h
  · rw [min_eq_left h]; linarith only [sq_nonneg (s-m-1+r)]
  · rw [min_eq_right h]; linarith only [sq_nonneg (1-r),sq_nonneg (s-m)]

lemma full {s m n r g : ℝ} (hr : r ≤ 1) (hn : n = min m s)
    (hg : n-g ≤ 4) :
    2*(1-r)*s-(s-m)^2-2*(1-r)*g ≤ (1-r)^2+8*(1-r) := by
  linarith only [rank hr hn,mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hr)]

lemma half {s m n r a : ℝ} (hr : r ≤ 1) (hn : n = min m s)
    (ha : n ≤ a) (hp : 0 ≤ n) :
    2*(1-r)*s-(s-m)^2-(1-r/2)*n ≤ (1-r)^2 + max (1-3*r/2) 0*a := by
  rcases le_total (1-3*r/2) 0 with h|h
  · rw [max_eq_right h]
    linarith only [rank hr hn,mul_nonpos_of_nonpos_of_nonneg h hp]
  · rw [max_eq_left h]
    linarith only [rank hr hn,mul_le_mul_of_nonneg_left ha h]

lemma residual (h : ℝ) : 1/3-(1-h)^3/3+8*h-4*h^2+4*(1-h)^2 = 4+1/3-(1-h)^3/3 := by ring

lemma cubic {h : ℝ} (hh : h ≤ 1) : 2*h*(1-h)^2-(1-h)^3/3 ≤ 32/147 := by
  linarith only [mul_nonneg (sq_nonneg (h-3/7)) (show 0 ≤ 9-7*h by linarith)]

-- Weighted finite-list identities for unequal rank intervals.
def mass : List (ℝ × ℝ) → ℝ
  | [] => 0
  | (w,k)::xs => w*k+mass xs
def cost (r : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | (w,k)::xs => ((r+w)^2-r^2)*k+cost (r+w) xs

theorem ordered {xs : List (ℝ × ℝ)} (hw : ∀ e ∈ xs, 0 ≤ e.1)
    (hk : ∀ e ∈ xs, 0 ≤ e.2 ∧ e.2 ≤ 1) (r : ℝ) :
    (mass xs)^2+2*r*mass xs ≤ cost r xs := by
  induction xs generalizing r with
  | nil => simp [mass,cost]
  | cons e xs ih =>
    obtain ⟨w,k⟩ := e
    have w0 : 0 ≤ w := hw _ (List.mem_cons_self ..)
    have k0 : 0 ≤ k ∧ k ≤ 1 := hk _ (List.mem_cons_self ..)
    have hxs : ∀ e ∈ xs, 0 ≤ e.1 := fun e h => hw e (List.mem_cons_of_mem _ h)
    have hks : ∀ e ∈ xs, 0 ≤ e.2 ∧ e.2 ≤ 1 := fun e h => hk e (List.mem_cons_of_mem _ h)
    have aux (l : List (ℝ × ℝ)) (h : ∀ e ∈ l, 0 ≤ e.1) (g : ∀ e ∈ l, 0 ≤ e.2 ∧ e.2 ≤ 1) :
        0 ≤ mass l := by
      induction l with
      | nil => simp [mass]
      | cons b bs hx =>
        obtain ⟨v,y⟩ := b
        exact add_nonneg (mul_nonneg (h _ (List.mem_cons_self ..)) (g _ (List.mem_cons_self ..)).1)
          (hx (fun i hi => h i (List.mem_cons_of_mem _ hi)) (fun i hi => g i (List.mem_cons_of_mem _ hi)))
    have m0 := aux xs hxs hks
    have u := sub_nonneg.mpr k0.2
    simp only [mass,cost]
    linarith only [ih hxs hks (r+w),mul_nonneg (mul_nonneg w0 u) m0,
      mul_nonneg (mul_nonneg (sq_nonneg w) k0.1) u]

-- Clipped dual with total tail W and internal-clique tail V.
lemma left (u t b W V : ℝ) :
    2*(t-u)*W+2*b*V-W^2-V^2 ≤ (t-u)^2+b^2 := by
  linarith only [sq_nonneg (W-(t-u)),sq_nonneg (V-b)]

lemma middle {u t b W V : ℝ} (hu : t-b ≤ u) (hv : V ≤ W) :
    2*(t-u)*W+2*b*V-W^2-V^2 ≤ (t+b-u)^2/2 := by
  linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv),
    sq_nonneg (W+V-(t+b-u)),sq_nonneg (W-V)]

lemma right {u t b W V : ℝ} (hu : t+b ≤ u) (hb : 0 ≤ b) (hv : V ≤ W) (hw : 0 ≤ W) :
    2*(t-u)*W+2*b*V-W^2-V^2 ≤ 0 := by
  linarith only [mul_nonneg (sub_nonneg.mpr hu) hw,mul_nonneg hb (sub_nonneg.mpr hv),
    sq_nonneg W,sq_nonneg V]

lemma integrated (t b : ℝ) : (t^3-b^3)/3+b^2*(t-b)+(2*b)^3/6=t^3/3+t*b^2 := by ring

lemma choose {t a b : ℝ} (he : 2*t*b=a^2) : 4*t*(b*a^2-t*b^2)=a^4 := by
  linarith only [congrArg (fun q => q^2) he,congrArg (fun q => q*a^2) he]
#print axioms row
#print axioms weight
#print axioms low
#print axioms block
#print axioms energy
#print axioms skipped
#print axioms rank
#print axioms full
#print axioms half
#print axioms residual
#print axioms cubic
#print axioms ordered
#print axioms left
#print axioms middle
#print axioms right
#print axioms integrated
#print axioms choose
end Transport
