import Fractional
/-! A weighted common-neighbour estimate for any symmetric pair marking. -/
namespace Fractional.Law
noncomputable section
set_option maxHeartbeats 2400000
variable {V : Type} [Fintype V]

def full (D : V → V → ℝ) (i j k : V) := D i j * D j k * D k i
def partialMask (D : V → V → ℝ) (i j k : V) :=
  if D i j+D j k+D k i = 1 ∨ D i j+D j k+D k i = 2 then (1:ℝ) else 0
def active (D : V → V → ℝ) (H : V → V → V → ℝ) (i j k : V) :=
  full D i j k * H i j k
def lost (D : V → V → ℝ) (H : V → V → V → ℝ) (i j k : V) :=
  partialMask D i j k * (1-H i j k)

variable (μ : Law V)
def common (D : V → V → ℝ) (i j : V) := μ.avg fun k => full D i j k
def occupied (D : V → V → ℝ) (H : V → V → V → ℝ) (i j : V) :=
  μ.avg (active D H i j)
def deg (D : V → V → ℝ) (i : V) := μ.avg (D i)
def cap (D : V → V → ℝ) (H : V → V → V → ℝ) (i j k : V) :=
  D i j * (1-H i j k) * (1-full D i j k) / 2
def surplus (a t : ℝ) := a*(t-a)+max (a-1/2) 0*(1-t)

omit [Fintype V] in
lemma fullCyc (D : V → V → ℝ) (i j k : V) :
    full D i j k = full D j k i := by unfold full; ring
omit [Fintype V] in
lemma bits (D : V → V → ℝ) (db : ∀ i j, D i j = 0 ∨ D i j = 1) (i j k : V) :
    full D i j k = 0 ∨ full D i j k = 1 := by
  unfold full
  rcases db i j with x|x <;> rcases db j k with y|y <;> rcases db k i with z|z <;>
    rw [x,y,z] <;> norm_num

lemma capSum (D : V → V → ℝ) (H : V → V → V → ℝ)
    (db : ∀ i j, D i j = 0 ∨ D i j = 1)
    (cyc : ∀ i j k, H i j k = H j k i)
    (hb : ∀ i j k, H i j k = 0 ∨ H i j k = 1) :
    3*μ.tri (cap D H) ≤ μ.tri (lost D H) := by
  rw [← μ.sum3]
  apply μ.triMono
  intro i j k
  have v : H i j k ≤ 1 := by rcases hb i j k with e|e <;> linarith
  unfold lost cap full partialMask
  rw [← cyc j k i,← cyc i j k]
  rcases db i j with x|x <;> rcases db j k with y|y <;> rcases db k i with z|z <;>
    rw [x,y,z] <;> norm_num <;> linarith

lemma fourCount (D : V → V → ℝ) (H : V → V → V → ℝ)
    (db : ∀ i j, D i j = 0 ∨ D i j = 1)
    (cyc : ∀ i j k, H i j k = H j k i)
    (sym : ∀ i j k, H i j k = H j i k)
    (hb : ∀ i j k, H i j k = 0 ∨ H i j k = 1)
    (free : ∀ i j k l, H i j k + H i j l + H k l i + H k l j ≤ 3) :
    μ.tri (active D H) ≤ 3*μ.tri (fun i j k => μ.occupied D H i j*(1-H i j k)) := by
  let F := fun i j k => active D H i j k * μ.avg (fun l => 1-H i j l)
  have fcyc (i j k) : active D H i j k = active D H j k i := by
    unfold active; rw [cyc i j k,fullCyc D i j k]
  have z : ∀ i j k, active D H i j k ≤ F i j k+F j k i+F k i j := by
    intro i j k
    unfold F
    rw [← fcyc j k i,← fcyc i j k]
    have q : active D H i j k = 0 ∨ H i j k = 1 ∧ active D H i j k = 1 := by
      unfold active
      rcases bits D db i j k with g|g <;> rcases hb i j k with e|e <;> simp [g,e]
    rcases q with g|⟨h,g⟩
    · rw [g]; simp
    have v : 1 ≤ μ.avg (fun l => (1-H i j l)+(1-H j k l)+(1-H k i l)) := by
      conv_lhs => rw [← μ.const 1]
      apply μ.mono
      intro l
      have a := free i j k l
      rw [← cyc i k l,← cyc j k l,sym i k l] at a
      linarith only [a,h]
    simp only [add] at v
    rw [g]; simpa only [one_mul] using v
  have b := μ.triMono z
  rw [sum3] at b
  have w : μ.tri F = μ.tri (fun i j k => μ.occupied D H i j*(1-H i j k)) := by
    unfold tri F occupied
    simp only [left,right]
  rwa [w] at b

lemma scalar (a t : ℝ) : 4*surplus a t ≤ t^2 := by
  unfold surplus
  rcases le_total a (1/2) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)];linarith only [sq_nonneg (t-2*a)]
  rw [max_eq_left (sub_nonneg.mpr h)]
  linarith only [sq_nonneg (1-t),sq_nonneg (1-2*a)]

lemma localPrice (D : V → V → ℝ) (H : V → V → V → ℝ)
    (db : ∀ i j, D i j = 0 ∨ D i j = 1)
    (hb : ∀ i j k, H i j k = 0 ∨ H i j k = 1) (i j : V) :
    μ.avg (fun k => μ.occupied D H i j*(1-H i j k)) ≤
      surplus (μ.occupied D H i j) (μ.common D i j)+μ.avg (cap D H i j) := by
  let a := μ.occupied D H i j
  let r := max (a-1/2) 0
  have point : ∀ k, a*(1-H i j k) ≤ a*(full D i j k-active D H i j k) +
      r*(1-full D i j k)+cap D H i j k := by
    intro k
    have r0 : 0 ≤ r := le_max_right _ _
    have r1 : a-1/2 ≤ r := le_max_left _ _
    rcases db i j with z|z
    · have q : a = 0 := by
        unfold a occupied active full
        simp [z]
      unfold cap active
      rw [q,z]
      simp [full,z,r0]
    unfold cap active
    rcases bits D db i j k with h|h <;> rcases hb i j k with v|v <;>
      rw [z,h,v] <;> linarith only [r0,r1]
  have p := μ.mono point
  simp only [add,left,sub,const] at p
  change _ ≤ a*(μ.common D i j-a)+r*(1-μ.common D i j)+μ.avg (cap D H i j) at p
  rw [left,sub,const]
  exact p

theorem commonLoss (D : V → V → ℝ) (H : V → V → V → ℝ)
    (db : ∀ i j, D i j = 0 ∨ D i j = 1)
    (cyc : ∀ i j k, H i j k = H j k i)
    (sym : ∀ i j k, H i j k = H j i k)
    (hb : ∀ i j k, H i j k = 0 ∨ H i j k = 1)
    (free : ∀ i j k l, H i j k + H i j l + H k l i + H k l j ≤ 3) :
    4*(μ.tri (active D H)-μ.tri (lost D H)) ≤ 3*μ.edge (fun i j => (μ.common D i j)^2) := by
  have a := μ.fourCount D H db cyc sym hb free
  have b := μ.capSum D H db cyc hb
  have h : ∀ i j, μ.avg (fun k => μ.occupied D H i j*(1-H i j k)) ≤
      (1/4)*(μ.common D i j)^2 + μ.avg (cap D H i j) := by
    intro i j
    linarith only [μ.localPrice D H db hb i j,scalar (μ.occupied D H i j) (μ.common D i j)]
  have r := μ.mono fun i => μ.mono (h i)
  simp only [add,left] at r
  unfold tri at a b ⊢
  unfold edge
  simp only [left] at a
  linarith only [a,b,r]

def thetaPair (D : V → V → ℝ) (i j : V) :=
  D i j*(min (μ.deg D i) (μ.deg D j))^2/(μ.deg D i+μ.deg D j)

lemma compare (D : V → V → ℝ) (db : ∀ i j, D i j = 0 ∨ D i j = 1)
    (ds : ∀ i j, D i j = D j i) (i j : V) :
    (μ.common D i j)^2 ≤ 2*μ.thetaPair D i j := by
  have h0 (i : V) : 0 ≤ μ.deg D i := μ.nonneg fun j => by rcases db i j with h|h <;> linarith
  have h1 (i : V) : μ.deg D i ≤ 1 := μ.le fun j => by rcases db i j with h|h <;> linarith
  have q : 0 ≤ μ.common D i j := μ.nonneg fun k => by rcases bits D db i j k with e|e <;> linarith
  have r : μ.common D i j ≤ min (μ.deg D i) (μ.deg D j) := by
    apply le_min <;> apply μ.mono <;> intro k <;> unfold full <;> rw [ds k i] <;>
      rcases db i j with x|x <;> rcases db j k with y|y <;> rcases db i k with z|z <;>
      rw [x,y,z] <;> norm_num
  unfold thetaPair
  rcases db i j with x|x
  · simp [common,full,x]
  rw [x,one_mul]
  rcases (add_nonneg (h0 i) (h0 j)).eq_or_lt with e|e
  · have f := r.trans (min_le_left _ _)
    have g : μ.common D i j = 0 := by linarith [h0 j]
    rw [g,←e];norm_num
  rw [← mul_div_assoc,le_div_iff₀ e]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add (h1 i) (h1 j))
    (sq_nonneg (μ.common D i j)),pow_le_pow_left₀ q r 2]

theorem harmonicLoss (D : V → V → ℝ) (H : V → V → V → ℝ)
    (db : ∀ i j, D i j = 0 ∨ D i j = 1)
    (ds : ∀ i j, D i j = D j i)
    (cyc : ∀ i j k, H i j k = H j k i)
    (sym : ∀ i j k, H i j k = H j i k)
    (hb : ∀ i j k, H i j k = 0 ∨ H i j k = 1)
    (free : ∀ i j k l, H i j k + H i j l + H k l i + H k l j ≤ 3) :
    2*(μ.tri (active D H)-μ.tri (lost D H)) ≤ 3*μ.edge (μ.thetaPair D) := by
  have a := μ.commonLoss D H db cyc sym hb free
  have b := μ.mono fun i => μ.mono (μ.compare D db ds i)
  simp only [left] at b
  unfold edge at *
  linarith only [a,b]
#print axioms commonLoss
#print axioms harmonicLoss
end
end Fractional.Law
