import Result
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Topology

noncomputable section
namespace Braid
variable {V : Type} [Fintype V]

def stepVal (i j k : J) (a : M) (e r x : ℝ) : ℝ :=
  (4/3*(r-x-11/9)^2-3*(r-x)^2)*(1-x*rate i)*(loss i : ℝ) +
   3*(r-x)*(1-x*rate i)*(1-x*rate j)*(3*(size a : ℝ)-5) +
   (1-x*rate i)*(1-x*rate j)*(1-x*rate k)*(9*e-5)
def slope (i j k : J) (a : M) (e r : ℝ) : ℝ :=
  (6*r-8/3*(r-11/9)-4/3*rate i*(r-11/9)^2)*(loss i : ℝ) + 3*r^2*rate i*(loss i : ℝ) -
  3*(1+r*(rate i+rate j))*(3*(size a : ℝ)-5) -
  (rate i+rate j+rate k)*(9*e-5)
def bend (i j k : J) (a : M) (e r : ℝ) : ℝ :=
  (4/3*(1+2*(r-11/9)*rate i)-3*(1+2*r*rate i))*(loss i : ℝ) +
  3*(rate i+rate j+r*rate i*rate j)*(3*(size a : ℝ)-5) +
  (rate i*rate j+rate i*rate k+rate j*rate k)*(9*e-5)
def cubic (i j k : J) (a : M) (e : ℝ) : ℝ :=
  (3-4/3)*rate i*(loss i : ℝ) - 3*rate i*rate j*(3*(size a : ℝ)-5) -
  rate i*rate j*rate k*(9*e-5)

lemma cubicId (i j k : J) (a : M) (e r x : ℝ) :
    stepVal i j k a e r x =
      stepVal i j k a e r 0 + x*(slope i j k a e r +
      x*(bend i j k a e r + x*cubic i j k a e)) := by
  unfold stepVal slope bend cubic
  ring

def balance (i j k : J) (a : M) (e r : ℝ) :=
  3600*(81/3600000000000000)*(dot i j k : ℝ) - 27*slope i j k a e r

set_option maxHeartbeats 1200000
lemma balance3 (i j k : J) (a b c : M) (e r : ℝ) (hr : 11/9 ≤ r)
    (ha : pairOK i j a) (hb : pairOK j k b) (hc : pairOK k i c)
    (he : e ≤ (tri a b c : ℝ)) :
    balance i j k a e r + balance j k i b e r + balance k i j c e r ≤ 0 := by
  have h := triangle i j k a b c ha hb hc he he he
  have aux (u v z : J) (x y : M) :
      81 * (localOld u x r + rate u * localNew u x y e r + (8/9)*(r-11/9)*(loss u : ℝ) + (4/9)*rate u*(r-11/9)^2*(loss u : ℝ)) +
      3600*(81/3600000000000000)*(dot u v z : ℝ) ≤ 3600 * surplus u v z x y e := by
    have e2 : (0:ℝ) ≤ bad u := by exact_mod_cast (pricesOK u).2.2.2.1
    unfold surplus bias
    have hu := line u x y e r hr
    linarith only [hu,e2]
  have u := aux i j k a c
  have v := aux j k i b a
  have z := aux k i j c b
  unfold localOld localNew at u v z
  unfold balance slope
  linarith only [h,u,v,z]

lemma tr_add (w : V → ℝ) (f g : V → V → V → ℝ) :
    triple w (fun i j k => f i j k + g i j k) = triple w f + triple w g := by
  simp only [triple,av_add]
lemma tr_mul (w : V → ℝ) (x : ℝ) (f : V → V → V → ℝ) :
    triple w (fun i j k => x*f i j k) = x * triple w f := by
  unfold triple
  simp only [av_mul]

variable (w : V → ℝ) (u : V → J) (t : V → V → M) (f : V → V → V → ℝ)
def velocity (r : ℝ) := triple w fun i j k => slope (u i) (u j) (u k) (t i j) (f i j k) r

theorem advance (h0 : ∀ i, 0 ≤ w i) (hf : permits u t f)
    (hc : ∀ i j k, f i j k = f j k i) (r : ℝ) (hr : 11/9 ≤ r) :
    0 ≤ velocity w u t f r := by
  have h : triple w (fun i j k => balance (u i) (u j) (u k) (t i j) (f i j k) r) ≤ 0 := by
    apply negative w h0
    intro i j k
    rw [← hc i j k, hc k i j]
    exact balance3 _ _ _ _ _ _ _ r hr (hf.1 i j) (hf.1 j k) (hf.1 k i) (hf.2 i j k)
  have hv : 0 ≤ triple w fun i j k => (dot (u i) (u j) (u k) : ℝ) := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg (h0 i) ?_
    exact dot_nonneg w u (u i)
  unfold balance at h
  simp only [sub_eq_add_neg] at h
  unfold velocity
  simp only [← neg_mul, tr_add,tr_mul] at h
  linarith only [hv,h]
#print axioms advance
end Braid
