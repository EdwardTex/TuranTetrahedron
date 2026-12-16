import Arrows
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FunProp
namespace Shadow
open Budget Finset Filter Topology
noncomputable section
set_option maxHeartbeats 2400000
variable {V : Type} [Fintype V]

def tilt (w f : V → ℝ) (t : ℝ) (x : V) := w x * (1 + t*f x)

lemma expand (w f : V → ℝ) (R : V → V → V → ℝ)
    (cyc : ∀ x y z, R x y z = R y z x) (t : ℝ) :
    tri (tilt w f t) R = tri w R +
    t * (3 * tri w (fun x y z => f x * R x y z) +
      t * tri w (fun x y z => (f x*f y + f y*f z + f z*f x) * R x y z) +
      t^2 * tri w (fun x y z => f x*f y*f z * R x y z)) := by
  let A := fun x y z => f x * R x y z
  have h : tri (tilt w f t) R = tri w (fun x y z => R x y z +
      t*(A x y z + A y z x + A z x y) +
      t^2*((f x*f y + f y*f z + f z*f x)*R x y z) +
      t^3*(f x*f y*f z*R x y z)) := by
    simp only [tri,avg,tilt,Finset.mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    unfold A
    rw [← cyc y z x, ← cyc x y z]
    ring
  rw [h]
  have h1 := rotate w A
  have h2 := rotate w (fun x y z => A y z x)
  unfold tri at h1 h2 ⊢
  simp only [Budget.add w,scale w]
  rw [h2,h1]
  unfold A
  simp only [scale w]
  ring

lemma improves (w f : V → ℝ) (R : V → V → V → ℝ)
    (cyc : ∀ x y z, R x y z = R y z x) (hw : w ∈ stdSimplex ℝ V)
    (zero : avg w f = 0) (pos : 0 < tri w (fun x y z => f x * R x y z)) :
    ∃ v ∈ stdSimplex ℝ V, tri w R < tri v R := by
  let P := fun t : ℝ => 3 * tri w (fun x y z => f x * R x y z) +
      t * tri w (fun x y z => (f x*f y + f y*f z + f z*f x) * R x y z) +
      t^2 * tri w (fun x y z => f x*f y*f z * R x y z)
  have a : ∀ᶠ t in 𝓝 (0:ℝ), 0 < P t := by
    have c : Continuous P := by unfold P; fun_prop
    exact continuousAt_const.eventually_lt c.continuousAt (by unfold P; simp; linarith)
  have b : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, 0 < 1 + t*f x := by
    rw [Filter.eventually_all]
    intro x
    have c : Continuous (fun t : ℝ => 1+t*f x) := by fun_prop
    exact continuousAt_const.eventually_lt c.continuousAt (by simp)
  have d : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hp,hf⟩ := (d.and ((a.and b).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨tilt w f t, ⟨fun x => mul_nonneg (hw.1 x) (hf x).le, ?_⟩, ?_⟩
  · change avg w (fun x => 1 + t*f x) = 1
    rw [Budget.add,scale,zero,const w hw.2]; ring
  · rw [expand w f R cyc]
    exact lt_add_of_pos_right _ (mul_pos ht hp)

-- The input cert is the averaged five-position inequality after dropping squares.
theorem transfer (R : V → V → V → ℝ) (cyc : ∀ x y z, R x y z = R y z x)
    (cert : ∀ w ∈ stdSimplex ℝ V, 0 < tri w R →
      ∃ k : V → ℝ, 0 < avg w k ∧ tri w (fun x y z => k x * R x y z) ≤ 0)
    (u : V → ℝ) (hu : u ∈ stdSimplex ℝ V) : tri u R ≤ 0 := by
  have ct : Continuous (fun w => tri w R) := by unfold tri avg; fun_prop
  obtain ⟨w,hw,hm⟩ := (isCompact_stdSimplex V).exists_isMaxOn ⟨u,hu⟩ ct.continuousOn
  by_contra! h
  have hp : 0 < tri w R := lt_of_lt_of_le h (hm hu)
  obtain ⟨k,hk,hs⟩ := cert w hw hp
  let f := fun x => avg w k - k x
  have zero : avg w f = 0 := by
    unfold f
    simp only [sub_eq_add_neg,← neg_one_mul (k _),Budget.add w,scale w,const w hw.2]
    ring
  have pos : 0 < tri w (fun x y z => f x * R x y z) := by
    have eq : tri w (fun x y z => f x * R x y z) =
        avg w k * tri w R - tri w (fun x y z => k x * R x y z) := by
      simp only [tri,avg,f,Finset.mul_sum,← Finset.sum_sub_distrib]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [eq]
    exact sub_pos.mpr (lt_of_le_of_lt hs (mul_pos hk hp))
  obtain ⟨v,hv,hg⟩ := improves w f R cyc hw zero pos
  exact (not_lt.mpr (hm hv)) hg


-- R = 5H - sum of the three ordered wedge indicators.
-- K is twice H plus the indicator of an open wedge with first position a leaf.
theorem fiveTest (R K : V → V → V → ℝ) (cyc : ∀ x y z, R x y z = R y z x)
    (lead : ∀ x y z, 2 * R x y z ≤ 5 * K x y z)
    (cert : ∀ w ∈ stdSimplex ℝ V, tri w (fun x y z =>
      avg w fun a => avg w fun b => K x y z * R x a b) ≤ 0)
    (u : V → ℝ) (hu : u ∈ stdSimplex ℝ V) : tri u R ≤ 0 := by
  refine transfer R cyc ?_ u hu
  intro w hw hp
  refine ⟨(fun x => avg w fun y => avg w fun z => K x y z), ?_, ?_⟩
  · have L : tri w (fun x y z => 2 * R x y z) ≤ tri w (fun x y z => 5 * K x y z) :=
      mono w hw.1 fun x => mono w hw.1 fun y => mono w hw.1 fun z => lead x y z
    unfold tri at L hp
    simp only [scale w] at L
    linarith
  · have e : ∀ x, avg w (fun y => avg w fun z =>
         (avg w fun a => avg w fun b => K x a b)*R x y z) =
        avg w (fun y => avg w fun z => avg w fun a => avg w fun b => K x y z * R x a b) := by
      intro x
      simp only [scale w]
      simp_rw [show ∀ y z, K x y z * (avg w fun a => avg w fun b => R x a b) =
        (avg w fun a => avg w fun b => R x a b) * K x y z from fun _ _ => mul_comm _ _]
      simp only [scale w]
      exact mul_comm _ _
    unfold tri
    simp_rw [e]
    exact cert w hw

-- A one-arrow face contributes 1 on the left and 1 on the right.
def both (a b : Dir) := m a * m b
def cross (a b : Dir) := o a * m b + m a * o b
theorem split (a b c : Dir) :
    both a (rev c) + both b (rev a) + both c (rev b) ≤
    3*m a*m b*m c + cross a (rev c) + cross b (rev a) + cross c (rev b) := by
  cases a <;> cases b <;> cases c <;> simp [both,cross,m,o,rev,reduceCtorEq]
  norm_num

-- M, Q, B denote E[m²], E[q²], E[mq]. L is the ordered O by M face mass.
theorem criterion (p M Q B L e h v : ℝ)
    (payment : p + 4/9*v ≤ 5/9 + e+3*L-(5*M+11*B+11*Q)/9)
    (separate : e ≤ h+2*L) (shadow : 5*h ≤ 3*M) :
    p + 4/9*v ≤ 5/9 + (2*M-55*B-55*Q+225*L)/45 := by linarith

theorem obstruction (p M Q B L e h v : ℝ)
    (payment : p + 4/9*v ≤ 5/9 + e+3*L-(5*M+11*B+11*Q)/9)
    (separate : e ≤ h+2*L) (shadow : 5*h ≤ 3*M) (mix : L ≤ Q)
    (over : 5/9 < p) : 20*v < 2*M-55*B+170*Q := by
  linarith [criterion p M Q B L e h v payment separate shadow]

theorem interval (q m : ℝ) (lo : m ≤ 23*q) (hi : 25*q ≤ 7*m) :
    2*m^2 - 55*m*q + 170*q^2 ≤ 0 := by
  have a : 0 ≤ q := by linarith
  linarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi),
    mul_nonneg a (sub_nonneg.mpr hi),sq_nonneg q]

#print axioms transfer
#print axioms fiveTest
#print axioms split
#print axioms criterion
#print axioms obstruction
#print axioms interval
end
end Shadow
