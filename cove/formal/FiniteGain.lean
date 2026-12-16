import Centered
noncomputable section
open Finset
namespace Tide.Center
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V]
def tri (H : Kernel V) (u v w : V → ℝ) :=
  ∑ i, ∑ j, ∑ k, H i j k * u i * v j * w k

def deg (H : Kernel V) (w : V → ℝ) (i : V) :=
  ∑ j, ∑ k, H i j k * w j * w k

lemma factor (H : Kernel V) (u w : V → ℝ) :
    tri H u w w = ∑ i, u i * deg H w i := by
  simp only [tri,deg,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  ring

lemma cycle {H : Kernel V} (h : Free H) (u v w : V → ℝ) :
    tri H u v w = tri H v w u := by
  unfold tri
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  rw [h.rotate i j k]
  ring

lemma inRange {H : Kernel V} (h : Free H) (u v w : V → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ tri H u v w ∧ tri H u v w ≤ Tide.mass u*Tide.mass v*Tide.mass w := by
  constructor
  · refine sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ => ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg (by rcases h.bit i j k with z|z <;> simp [z])
      (hu i)) (hv j)) (hw k)
  · unfold Tide.mass tri
    rw [sum_mul, sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum (a:=u i), sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by rcases h.bit i j k with z|z <;> simp [z,hu i]) (hv j)) (hw k)

lemma mix {H : Kernel V} (h : Free H) (u v : V → ℝ) (r s : ℝ) :
    energy H (fun i => r*u i+s*v i) =
    r^3*tri H u u u + 3*r^2*s*tri H u u v + 3*r*s^2*tri H v v u + s^3*tri H v v v := by
  have aux : energy H (fun i => r*u i+s*v i) =
      r^3*tri H u u u + r^2*s*(tri H u u v+tri H u v u+tri H v u u) +
      r*s^2*(tri H v v u+tri H v u v+tri H u v v)+s^3*tri H v v v := by
    simp only [energy,tri,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    ring
  rw [aux,cycle h u u v,cycle h u v u,cycle h v v u,cycle h v u v]
  ring

lemma splitTri {H : Kernel V} (h : Free H) (u v : V → ℝ) :
    tri H v (u+v) (u+v) = tri H u u v + 2*tri H v v u + tri H v v v := by
  have aux : tri H v (u+v) (u+v) =
      tri H v u u + tri H v v u + tri H v u v + tri H v v v := by
    simp only [tri,Pi.add_apply,← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    ring
  rw [aux,cycle h v u u,← cycle h v v u]
  ring

lemma scaled {x y : ℝ} (h : 0 ≤ x ∧ x ≤ y) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ x = a*y := by
  rcases eq_or_lt_of_le (h.1.trans h.2) with hy|hy
  · exact ⟨0,le_rfl,by norm_num,by linarith [h.1,h.2]⟩
  · exact ⟨x/y,div_nonneg h.1 hy.le,(div_le_one hy).mpr h.2,(div_mul_cancel₀ _ hy.ne').symm⟩


def testValue (H : Kernel V) (w f : V → ℝ) :=
  ∑ i, w i * f i * (deg H w i - energy H w)

def move (w f : V → ℝ) (s : ℝ) : V → ℝ :=
  fun i => w i * (1+s*(f i - Tide.mass (w*f)))

theorem gain {H : Kernel V} (h : Free H) (w f : V → ℝ)
    (hw : w ∈ stdSimplex ℝ V) (hf : ∀ i, -1 ≤ f i ∧ f i ≤ 1)
    (hx : 0 ≤ testValue H w f) :
    let y := move w f (2*testValue H w f)
    y ∈ stdSimplex ℝ V ∧ energy H w + 3*testValue H w f ^ 2 ≤ energy H y := by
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
  let s := 2*diff a b c d m
  have hs : 0 ≤ s := by unfold s; linarith
  have hs' : s ≤ 1/2 := by
    unfold s; linarith [atMost a b c d m ha hb hc hb' hc' hd' hm hl]
  let r := 1-2*m*s
  let t := 1+2*(1-m)*s
  have er : 0 ≤ r := by
    unfold r; linarith only [mul_le_of_le_one_left hs hl,hs']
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
    have z := linearGain a b c d m ha hb hc hd hb' hc' hd' hm hl hx
    apply le_trans (b := curve a b c d (m+mass m*s))
    · unfold s; linarith only [z]
    · apply le_of_eq
      unfold r t curve mass m
      ring
#print axioms gain


def deviation (H : Kernel V) (w : V → ℝ) :=
  ∑ i, w i * |deg H w i - energy H w|

def side (H : Kernel V) (w : V → ℝ) (i : V) : ℝ :=
  if deg H w i < energy H w then -1 else 1

theorem degreeGain {H : Kernel V} (h : Free H) (w : V → ℝ)
    (hw : w ∈ stdSimplex ℝ V) :
    let y := move w (side H w) (2*deviation H w)
    y ∈ stdSimplex ℝ V ∧ energy H w + 3*deviation H w ^ 2 ≤ energy H y := by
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
  exact gain h w _ hw hf h0

theorem slopeBound {H : Kernel V} (h : Free H) (w : V → ℝ)
    (hw : w ∈ stdSimplex ℝ V) (hc : Certified H) :
    energy H w + 3*deviation H w ^ 2 ≤ U := by
  obtain ⟨hy,hl⟩ := degreeGain h w hw
  exact hl.trans (weighted hc _ hy)

#print axioms degreeGain
#print axioms slopeBound
end Tide.Center
