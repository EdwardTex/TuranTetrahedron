import GeneralizedFDF.Multipartite
import GeneralizedFDF.Sharp

open Pivot Finset
namespace GeneralizedFDF.Model
noncomputable section
variable {V : Type} [Fintype V] (G : Model V)

/-- Restrict the sampling space to the types with positive mass. -/
abbrev Support := {i : V // 0 < G.w i}

lemma support_sum (f : V → ℝ) :
    I (fun i : G.Support => G.w i) (fun i => f i) = I G.w f := by
  let s := univ.filter (fun i => 0 < G.w i)
  have hs (i : V) : i ∈ s ↔ 0 < G.w i := by simp [s]
  unfold I
  rw [← sum_subtype s hs (fun i => G.w i * f i)]
  refine sum_subset (subset_univ _) ?_
  intro i _ hi
  have hz : G.w i = 0 := le_antisymm (le_of_not_gt fun h => hi ((hs i).2 h)) (G.hw i)
  rw [hz,zero_mul]

def supported : Model G.Support where
  w i := G.w i
  hw i := G.hw i
  total := by
    have h := G.support_sum (fun _ => 1)
    simpa [I,G.total] using h
  arc i j := G.arc i j
  trich i j := G.trich i j
  H i j k := G.H i j k
  bounds i j k := G.bounds i j k
  swap i j k := G.swap i j k
  cyc i j k := G.cyc i j k
  source i j k := G.source i j k
  isolated i j k := G.isolated i j k
  free i j k l := G.free i j k l

theorem support_density : G.supported.p = G.p := by
  unfold p
  change (I (fun i : G.Support => G.w i) fun x =>
    I (fun i : G.Support => G.w i) fun y =>
      I (fun i : G.Support => G.w i) fun z => G.H x y z) = _
  simp_rw [G.support_sum]
  have outer (x : V) := G.support_sum (fun y => I G.w (G.H x y))
  simp_rw [outer]
  exact G.support_sum (fun x => I G.w fun y => I G.w (G.H x y))

private lemma term_le {f : V → ℝ} (hf : ∀ i, 0 ≤ f i) (i : V) :
    G.w i * f i ≤ I G.w f :=
  single_le_sum (f := fun j => G.w j * f j)
    (fun j _ => mul_nonneg (G.hw j) (hf j)) (mem_univ i)

lemma defect_le (x y z : V) :
    G.w x * (G.w y * (G.w z * G.defect x y z)) ≤ G.gap := by
  have d (i j k : V) : 0 ≤ G.defect i j k :=
    mul_nonneg (mul_nonneg (G.M_nonneg i j) (G.M_nonneg i k))
      (sub_nonneg.mpr (G.M_le_one j k))
  have a := G.term_le (d x y) z
  have b := G.term_le (f := fun j => I G.w (G.defect x j))
    (fun j => pos G.hw (d x j)) y
  have c := G.term_le (f := fun i => I G.w fun j => I G.w (G.defect i j))
    (fun i => pos G.hw fun j => pos G.hw (d i j)) x
  exact (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left a (G.hw y)).trans b) (G.hw x)).trans c

/-- A zero one-arc defect forces transitivity on the positive support,
even if zero-weight vertices violate transitivity in the ambient graph. -/
theorem multipartite_support (h : G.gap = 0) : G.supported.Multipartite := by
  intro i j k hij hjk
  change G.M i j = 1 at hij
  change G.M j k = 1 at hjk
  change G.M i k = 1
  rcases Parts.dich G i k with hik | hik
  · have h1 : G.defect j i k = 1 := by
      simp [defect, G.M_symm j i, hij, hjk, hik]
    have h2 := G.defect_le j i k
    rw [h1,h,mul_one] at h2
    exact False.elim ((not_le_of_gt (mul_pos j.property (mul_pos i.property k.property))) h2)
  · exact hik

theorem zero_gap_bound (h : G.gap = 0) : G.p ≤ 5/9 := by
  rw [← G.support_density]
  exact G.supported.multipartite_bound (G.multipartite_support h)

/-- Necessary conditions on any weighted violation, including fractional faces. -/
theorem counterexample_constraints (h : 5/9 < G.p) :
    1/3 < I G.w G.b ∧ I G.w G.b < 11/21 ∧ 0 < G.gap ∧
    7/4 * (I G.w G.b - 3/7)^2 + 6 * G.D + 2 * G.gap < 1/63 := by
  obtain ⟨h₁,h₂,h₃⟩ := G.necessary h
  exact ⟨h₁,h₂,lt_of_le_of_ne G.gap_nonneg (fun e => (not_le_of_gt h) (G.zero_gap_bound e.symm)),h₃⟩

end
end GeneralizedFDF.Model
