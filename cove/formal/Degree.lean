import Curve
import Cross
noncomputable section
namespace Tide.Center
open Finset
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V]
theorem gainSharp {H : Kernel V} (h : Free H) (w f : V → ℝ)
    (hw : w ∈ stdSimplex ℝ V) (hf : ∀ i, -1 ≤ f i ∧ f i ≤ 1)
    (hx : 0 ≤ testValue H w f) :
    let y := move w f (12/5*testValue H w f)
    y ∈ stdSimplex ℝ V ∧ energy H w + 18/5*testValue H w f ^ 2 ≤ energy H y := by
  let u := fun i => w i*((1-f i)/2)
  let v := fun i => w i*((1+f i)/2)
  have hu : ∀ i, 0 ≤ u i :=
    fun i => mul_nonneg (hw.1 i) (by linarith [(hf i).2])
  have hv : ∀ i, 0 ≤ v i :=
    fun i => mul_nonneg (hw.1 i) (by linarith [(hf i).1])
  let m := Tide.mass v
  have hw0 : Tide.mass w = 1 := hw.2
  have hw1 : w = u+v := by funext i; simp only [Pi.add_apply,u,v]; ring
  have hn : Tide.mass u = 1-m := by
    rw [hw1] at hw0
    simp only [Tide.mass,Pi.add_apply,sum_add_distrib] at hw0
    unfold m Tide.mass
    linarith
  have hm : 0 ≤ m := sum_nonneg fun i _ => hv i
  have hl : m ≤ 1 := by
    have e : 0 ≤ Tide.mass u := sum_nonneg fun i _ => hu i
    linarith
  have ha0 := inRange h u u u hu hu hu
  have hb0 := inRange h u u v hu hu hv
  have hc0 := inRange h v v u hv hv hu
  have hd0 := inRange h v v v hv hv hv
  rw [hn] at ha0 hb0 hc0
  obtain ⟨a,ha,_,ea⟩ := scaled ha0
  obtain ⟨b,hb,hb',eb⟩ := scaled hb0
  obtain ⟨c,hc,hc',ec⟩ := scaled hc0
  obtain ⟨d,hd,hd',ed⟩ := scaled hd0
  have e0 : energy H w = curve a b c d m := by
    have aux := mix h u v 1 1
    simp only [one_mul,ea,eb,ec,ed] at aux
    rw [hw1]
    change energy H (fun i => u i+v i) = _
    rw [aux]
    unfold curve m
    ring
  have e1 : tri H v w w = tri H u u v + 2*tri H v v u + tri H v v v := by
    rw [hw1]; exact splitTri h u v
  have ef : Tide.mass (w*f) = 2*m-1 := by
    have aux : Tide.mass (w*f) = 2*Tide.mass v - Tide.mass w := by
      simp only [Tide.mass,Pi.mul_apply,mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by dsimp [v]; ring
    rw [aux,hw0]
  have eq : testValue H w f = diff a b c d m := by
    have aux : testValue H w f =
        2*tri H v w w - tri H w w w - Tide.mass (w*f)*energy H w := by
      simp only [testValue,factor,Tide.mass,Pi.mul_apply,mul_sum,sum_mul,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by dsimp [v]; ring
    rw [aux,show tri H w w w = energy H w from rfl,e1,e0,ef,eb,ec,ed]
    unfold diff curve mass m
    ring
  rw [eq] at hx ⊢
  let s := 12/5*diff a b c d m
  have hs : 0 ≤ s := by unfold s; linarith
  have hs' : 2*m*s ≤ 1 := validStep a b c d m ha hb hc hb' hc' hd' hm hl
  have hh : 2*(b+c)*(m^2*(1-m)^2) ≤ 3*(m^2*(1-m)^2) := by
    have e := crossMass h u v hu hv
    rw [eb,ec,hn] at e
    unfold m
    linarith only [e]
  let r := 1-2*m*s
  let t := 1+2*(1-m)*s
  have er : 0 ≤ r := by
    unfold r; linarith only [hs']
  have et : 0 ≤ t := by
    unfold t; linarith only [mul_nonneg (sub_nonneg.mpr hl) hs]
  have hy : move w f s = fun i => r*u i+t*v i := by
    funext i
    simp only [move,ef,r,t,u,v]
    ring
  change move w f s ∈ stdSimplex ℝ V ∧ _ ≤ energy H (move w f s)
  rw [hy]
  constructor
  · refine ⟨fun i => add_nonneg (mul_nonneg er (hu i)) (mul_nonneg et (hv i)), ?_⟩
    simp only [sum_add_distrib,← mul_sum]
    change r*Tide.mass u+t*m = 1
    rw [hn]
    unfold r t
    ring
  · rw [mix h u v r t,e0,ea,eb,ec,ed]
    have z := linearSharp a b c d m ha hb hc hd hb' hc' hd' hm hl hx hh
    apply le_trans (b := curve a b c d (m+mass m*s))
    · unfold s; linarith only [z]
    · apply le_of_eq
      unfold r t curve mass m
      ring
#print axioms gainSharp


theorem degreeSharp {H : Kernel V} (h : Free H) (w : V → ℝ)
    (hw : w ∈ stdSimplex ℝ V) :
    let y := move w (side H w) (12/5*deviation H w)
    y ∈ stdSimplex ℝ V ∧ energy H w + 18/5*deviation H w ^ 2 ≤ energy H y := by
  have hf (i : V) : -1 ≤ side H w i ∧ side H w i ≤ 1 := by
    unfold side; split <;> norm_num
  have ht : testValue H w (side H w) = deviation H w := by
    refine sum_congr rfl fun i _ => ?_
    unfold side
    split
    · next lt =>
      rw [abs_of_neg (sub_neg.mpr lt)]
      ring
    · next ge =>
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt ge))]
      ring
  have h0 : 0 ≤ deviation H w :=
    sum_nonneg fun i _ => mul_nonneg (hw.1 i) (abs_nonneg _)
  rw [← ht] at h0 ⊢
  exact gainSharp h w _ hw hf h0

theorem slopeSharp {H : Kernel V} (h : Free H) (w : V → ℝ)
    (hw : w ∈ stdSimplex ℝ V) (hc : Certified H) :
    energy H w + 18/5*deviation H w ^ 2 ≤ U := by
  obtain ⟨hy,hl⟩ := degreeSharp h w hw
  exact hl.trans (weighted hc _ hy)

#print axioms degreeSharp
#print axioms slopeSharp
end Tide.Center
