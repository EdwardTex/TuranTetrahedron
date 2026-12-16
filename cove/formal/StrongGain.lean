import Degree
noncomputable section
open Finset
namespace Tide.Center
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V]
def clipGain (H : Kernel V) (w v : V → ℝ) :=
  max 0 (energy H (fun i => v i / Tide.mass v) - energy H w)

lemma normalize (H : Kernel V) (w v : V → ℝ) (hv : ∀ i, 0 ≤ v i) :
    energy H v - energy H w * (Tide.mass v)^3 ≤ (Tide.mass v)^3 * clipGain H w v := by
  have hz : 0 ≤ Tide.mass v := sum_nonneg fun i _ => hv i
  have e : energy H (fun i => v i / Tide.mass v) = energy H v / (Tide.mass v)^3 := by
    simp only [energy, div_eq_mul_inv, sum_mul, inv_pow]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    ring
  rcases eq_or_lt_of_le hz with h|h
  · have he : ∀ i, v i = 0 := fun i =>
      (sum_eq_zero_iff_of_nonneg (s:=univ) (f:=v) (fun j _ => hv j)).mp h.symm i (mem_univ i)
    simp [← h,energy,he]
  · have he := le_max_right (0:ℝ) (energy H (fun i => v i / Tide.mass v)-energy H w)
    change _ ≤ clipGain H w v at he
    rw [e, sub_le_iff_le_add, div_le_iff₀ (pow_pos h 3)] at he
    linarith only [he]

lemma energyOne (v : V → ℝ) :
    energy (fun _ _ _ => 1) v = (Tide.mass v)^3 := by
  unfold energy Tide.mass
  rw [pow_succ,pow_two]
  simp only [one_mul]
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum (a:=v i),sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]

lemma secondOne (w f : V → ℝ) (hw : w ∈ stdSimplex ℝ V) :
    Tide.second (fun _ _ _ => 1) w f = (Tide.mass (w*f))^2 := by
  let J : Kernel V := fun _ _ _ => 1
  have e (t : ℝ) : Tide.mass (tilt w f t) = 1+t*Tide.mass (w*f) := by
    simp only [Tide.mass,tilt,mul_add,mul_one,Pi.mul_apply,sum_add_distrib,hw.2,mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  have p := expansion J w f 1
  have n := expansion J w f (-1)
  unfold J at p n
  have h : Tide.mass w = 1 := hw.2
  rw [energyOne, e, energyOne,h] at p n
  linarith only [p,n]

omit [Fintype V] in
lemma bounds {f : V → ℝ} (hf : ∀ i, -1 ≤ f i ∧ f i ≤ 1) (i j : V) :
    -1 ≤ f i*f j ∧ f i*f j ≤ 1 := by
  rw [← abs_le,abs_mul]
  exact (mul_le_mul (abs_le.mpr (hf i)) (abs_le.mpr (hf j)) (abs_nonneg _) (by norm_num)).trans
    (by norm_num)

lemma meanBound (w f : V → ℝ) (hw : w ∈ stdSimplex ℝ V)
    (hf : ∀ i, -1 ≤ f i ∧ f i ≤ 1) : -1 ≤ Tide.mass (w*f) ∧ Tide.mass (w*f) ≤ 1 := by
  have hu := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (hf i).2 (hw.1 i)
  have hl := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (hf i).1 (hw.1 i)
  simp only [mul_one,mul_neg,sum_neg_distrib,hw.2] at hu hl
  exact ⟨hl,hu⟩

def curv (H : Kernel V) (w f : V → ℝ) :=
  Tide.second H w f - energy H w * Tide.mass (w*f)^2


lemma boundedTriple (x y z : ℝ) (hx : -1 ≤ x ∧ x ≤ 1) (hy : -1 ≤ y ∧ y ≤ 1)
    (hz : -1 ≤ z ∧ z ≤ 1) : -1/3 ≤ (x*y+x*z+y*z)/3 := by
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2))
    (sub_nonneg.mpr hz.2),mul_nonneg (mul_nonneg (show 0 ≤ 1+x by linarith [hx.1])
    (show 0 ≤ 1+y by linarith [hy.1])) (show 0 ≤ 1+z by linarith [hz.1])]

lemma clamp (u t e : ℝ) (hu : -1/3 ≤ u) (hu' : u ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (he : 0 ≤ e) (he' : e ≤ 1) :
    4*e*(u-t) ≤ (1-t)*(1+3*u) := by
  by_cases h : t ≤ u
  · linarith only [mul_le_mul_of_nonneg_right he' (sub_nonneg.mpr h),
      mul_nonneg (sub_nonneg.mpr hu') (show 0 ≤ 1+3*t by linarith)]
  · linarith only [mul_nonpos_of_nonneg_of_nonpos he (show u-t ≤ 0 by linarith),
      mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ 1+3*u by linarith)]

theorem signsSharp (x m a c gp gn : ℝ) (hx : 0 ≤ x) (hs : 4*x ≤ (1-m^2)*(1+3*m^2))
    (plus : 3*a+3*x+c ≤ (1+m)^3*gp) (minus : -3*a+3*x-c ≤ (1-m)^3*gn) :
    18/5*x^2 ≤ ((1+m)^3*gp+(1-m)^3*gn)/((1+m)^3+(1-m)^3) := by
  have h : 0 ≤ 1+3*m^2 := by positivity
  have u : x*(1+3*m^2) ≤ 64/81 := by
    linarith only [mul_le_mul_of_nonneg_right hs h,
      mul_nonneg (sq_nonneg (9*m^2-5)) (show 0 ≤ 9*m^2+7 by positivity)]
  rw [le_div_iff₀ (show 0 < (1+m)^3+(1-m)^3 by linarith [sq_nonneg m])]
  linarith only [plus,minus,hx,mul_le_mul_of_nonneg_left u hx]

theorem cap {H : Kernel V} (h : Free H) (w f : V → ℝ)
    (hw : w ∈ stdSimplex ℝ V) (hf : ∀ i, -1 ≤ f i ∧ f i ≤ 1) :
    4 * curv H w f ≤ (1 - Tide.mass (w*f)^2)*(1+3*Tide.mass (w*f)^2) := by
  let b := Tide.mass (w*f)^2
  have hu : b ≤ 1 := by
    have e := meanBound w f hw hf
    unfold b
    linarith only [mul_nonneg (sub_nonneg.mpr e.2) (sub_nonneg.mpr e.1)]
  let J : Kernel V := fun _ _ _ => 1
  have ha : 4 * (Tide.second H w f - b * energy H w) ≤
      (1-b)*(energy J w + 3*Tide.second J w f) := by
    simp only [Tide.second,energy,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
    let t := (f i*f j+f i*f k+f j*f k)/3
    have lt : -1/3 ≤ t := boundedTriple _ _ _ (hf i) (hf j) (hf k)
    have gt : t ≤ 1 := by
      unfold t; linarith only [(bounds hf i j).2,(bounds hf i k).2,(bounds hf j k).2]
    have he : 0 ≤ H i j k ∧ H i j k ≤ 1 := by
      rcases h.bit i j k with e|e <;> simp [e]
    have r := clamp t b _ lt gt (sq_nonneg _) hu he.1 he.2
    have v := mul_le_mul_of_nonneg_right r
      (mul_nonneg (mul_nonneg (hw.1 i) (hw.1 j)) (hw.1 k))
    unfold J
    unfold t at v
    linarith only [v]
  unfold J at ha
  rw [secondOne w f hw,energyOne,show Tide.mass w = 1 from hw.2] at ha
  unfold curv
  unfold b at ha
  linarith only [ha]


def quadraticMove (H : Kernel V) (w f : V → ℝ) :=
  let a := Tide.mass (w*f)
  ((1+a)^3*clipGain H w (tilt w f 1)+(1-a)^3*clipGain H w (tilt w f (-1)))/
      ((1+a)^3+(1-a)^3)

theorem quadratic {H : Kernel V} (h : Free H) (w f : V → ℝ)
    (hw : w ∈ stdSimplex ℝ V) (hf : ∀ i, -1 ≤ f i ∧ f i ≤ 1)
    (hx : 0 ≤ curv H w f) : 18/5 * (curv H w f)^2 ≤ quadraticMove H w f := by
  let m := Tide.mass (w*f)
  have e (t : ℝ) : Tide.mass (tilt w f t) = 1+t*m := by
    simp only [m,Tide.mass,tilt,mul_add,mul_one,Pi.mul_apply,sum_add_distrib,hw.2,mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  have hu : m^2 ≤ 1 := by
    have b := meanBound w f hw hf
    unfold m
    linarith only [mul_nonneg (sub_nonneg.mpr b.2) (sub_nonneg.mpr b.1)]
  have pp := normalize H w (tilt w f 1) (fun i =>
    mul_nonneg (hw.1 i) (show 0 ≤ 1+1*f i by linarith [(hf i).1]))
  have nn := normalize H w (tilt w f (-1)) (fun i =>
    mul_nonneg (hw.1 i) (show 0 ≤ 1+(-1)*f i by linarith [(hf i).2]))
  rw [expansion,e,one_mul] at pp
  rw [expansion,e,neg_one_mul,← sub_eq_add_neg] at nn
  refine signsSharp _ m (first H w f - m*energy H w)
    (energy H (w*f)-m^3*energy H w) _ _ hx (cap h w f hw hf) ?_ ?_
  · unfold curv
    unfold m at *
    linarith only [pp]
  · unfold curv
    unfold m at *
    linarith only [nn]

def selected (H : Kernel V) (w f : V → ℝ) :=
  energy H (w*f)-energy H w*Tide.mass (w*f)^3

theorem selectGain {H : Kernel V} (h : Free H) (w f : V → ℝ)
    (hw : w ∈ stdSimplex ℝ V) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (hx : 0 ≤ selected H w f) :
    18/5*(selected H w f)^2 ≤ clipGain H w (w*f) := by
  let u := w*f
  have hu (i : V) : 0 ≤ u i := mul_nonneg (hw.1 i) (hf i).1
  have hu' (i : V) : u i ≤ w i := mul_le_of_le_one_right (hw.1 i) (hf i).2
  have he : energy H u ≤ energy H w := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
    have hz : 0 ≤ H i j k := by rcases h.bit i j k with e|e <;> simp [e]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hu' i) hz)
      (hu' j) (hu j) (mul_nonneg hz (hw.1 i))) (hu' k) (hu k)
        (mul_nonneg (mul_nonneg hz (hw.1 i)) (hw.1 j))
  have hh : energy H u ≤ Tide.mass u ^ 3 := by
    rw [pow_succ,pow_two]
    exact (inRange h u u u hu hu hu).2
  have hl : 0 ≤ Tide.mass u := sum_nonneg fun i _ => hu i
  have hr : Tide.mass u ≤ 1 := (sum_le_sum (s:=univ) fun i _ => hu' i).trans_eq hw.2
  have hd : Tide.mass u ^3 ≤ 1 := pow_le_one₀ hl hr
  have step := normalize H w u hu
  have bound : selected H w f ≤ Tide.mass u ^ 3 * (1-Tide.mass u ^ 3) := by
    change energy H u - energy H w * Tide.mass u ^3 ≤ _
    linarith only [mul_le_mul_of_nonneg_right he (pow_nonneg hl 3),
    mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hd)]

  have lim : selected H w f ≤ 1/4 := by linarith only [bound,sq_nonneg (Tide.mass u^3-1/2)]
  have st : selected H w f ≤ clipGain H w (w*f) := step.trans
    (mul_le_of_le_one_left (le_max_left _ _) hd)
  linarith only [hx,st,mul_le_mul_of_nonneg_left lim hx]

inductive Test (V : Type) where
  | lin (f : V → ℝ) (hf : ∀ i, -1 ≤ f i ∧ f i ≤ 1)
  | quad (f : V → ℝ) (hf : ∀ i, -1 ≤ f i ∧ f i ≤ 1)
  | sel (f : V → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)

def value (H : Kernel V) (w : V → ℝ) : Test V → ℝ
  | .lin f _ => testValue H w f
  | .quad f _ => curv H w f
  | .sel f _ => selected H w f

def reward (H : Kernel V) (w : V → ℝ) : Test V → ℝ
  | .lin f _ => if testValue H w f < 0 then 0 else
      energy H (move w f (12/5*testValue H w f)) - energy H w
  | .quad f _ => if curv H w f < 0 then 0 else quadraticMove H w f
  | .sel f _ => if selected H w f < 0 then 0 else clipGain H w (w*f)

theorem single {H : Kernel V} (h : Free H) (w : V → ℝ)
    (hw : w ∈ stdSimplex ℝ V) (r : Test V) :
    0 ≤ reward H w r ∧ (0 ≤ value H w r → 18/5*(value H w r)^2 ≤ reward H w r) := by
  have aux (v y : ℝ) (he : 0 ≤ v → 18/5*v^2 ≤ y) :
      0 ≤ (if v < 0 then (0:ℝ) else y) ∧
      (0 ≤ v → 18/5*v^2 ≤ if v < 0 then 0 else y) := by
    split
    · next hv => exact ⟨le_rfl,fun hu => False.elim ((not_lt.mpr hu) hv)⟩
    · next hv => exact ⟨le_trans (by positivity) (he (le_of_not_gt hv)),he⟩
  cases r with
  | lin f hf =>
    apply aux
    intro hx
    exact le_sub_iff_add_le'.mpr (gainSharp h w f hw hf hx).2
  | quad f hf => exact aux _ _ (quadratic h w f hw hf)
  | sel f hf => exact aux _ _ (selectGain h w f hw hf)

theorem randomGain {H : Kernel V} (h : Free H) (w : V → ℝ)
    (hw : w ∈ stdSimplex ℝ V) {I : Type} [Fintype I]
    (p : I → ℝ) (hp : p ∈ stdSimplex ℝ I) (T : I → Test V)
    (θ : ℝ) (ht : 0 ≤ θ) (he : θ ≤ ∑ i, p i*value H w (T i)) :
    18/5*θ^2 ≤ ∑ i, p i*reward H w (T i) := by
  have aux (i : I) : 36/5*θ*value H w (T i)-18/5*θ^2 ≤ reward H w (T i) := by
    obtain ⟨hg,step⟩ := single h w hw (T i)
    by_cases hv : 0 ≤ value H w (T i)
    · linarith only [step hv,sq_nonneg (value H w (T i)-θ)]
    · linarith only [hg,sq_nonneg θ,mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_ge hv)]
  have h1 := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (aux i) (hp.1 i))
  simp only [mul_sub, mul_left_comm (p _) (36/5*θ), Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, hp.2] at h1
  linarith only [h1,mul_le_mul_of_nonneg_left he ht]

#print axioms normalize
#print axioms cap
#print axioms quadratic
#print axioms selectGain
#print axioms randomGain
end Tide.Center
