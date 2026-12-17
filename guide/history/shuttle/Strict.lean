import Count
namespace Shuttle
noncomputable section
open Cloth Finset
open scoped Classical
set_option maxHeartbeats 1300000

lemma unitSquare (a b : ℝ) (h : 0 < b) : 2*a ≤ b + a^2/b := by
  rw [←sub_le_iff_le_add',le_div_iff₀ h]
  linarith only [sq_nonneg (a-b)]
lemma jointBound {s t f p g : ℝ} (a : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hp : 0 ≤ p) (hg : 0 ≤ g) (hc : f^2 ≤ p+g) :
    2*f+2*a ≤ s+t+(p+a^2)/s+(g+a^2)/t := by
  rw [add_div,add_div]
  rcases le_total s t with h|h
  · have r := div_le_div_of_nonneg_right hc ht.le
    rw [add_div] at r
    linarith only [r,unitSquare f t ht,unitSquare a s hs,
      div_le_div_of_nonneg_left hp hs h,div_nonneg (sq_nonneg a) ht.le]
  · have r := div_le_div_of_nonneg_right hc hs.le
    rw [add_div] at r
    linarith only [r,unitSquare f s hs,unitSquare a t ht,
      div_le_div_of_nonneg_left hg ht h,div_nonneg (sq_nonneg a) hs.le]
variable {V Y : Type} [Fintype V] [Fintype Y] (m : Mass V) (n : Mass Y)
lemma insidePositive (U : V → Prop) (i : V) (h : U i) : 0 < m.vol U := by
  have e := single_le_sum (f:=fun j => if U j then m.w j else 0)
    (fun j _ => by dsimp only; split; exact (m.pos j).le; exact le_rfl) (mem_univ i)
  simp only [if_pos h] at e
  exact lt_of_lt_of_le (m.pos i) e
lemma divPay {a b : ℝ} (h : 0 ≤ b) : a*(b/a) ≤ b := by
  by_cases u : a=0
  · simpa [u] using h
  · exact le_of_eq (mul_div_cancel₀ b u)

lemma jointAvg (U : Y → V → Prop) (f : Y → V → ℝ) (p : V → ℝ) (g : Y → ℝ)
    {t : ℝ} (a : ℝ) (ht : 0 < t) (hp : ∀ i, 0 ≤ p i) (hg : ∀ j, 0 ≤ g j)
    (outside : ∀ j i, ¬U j i → f j i = 0) (hc : ∀ j i, (f j i)^2 ≤ p i+g j) :
    2*av n (fun j => av m (f j)) + 2*a*av n (fun j => m.vol (U j)) ≤
      energy m n U + t*rms n (fun j => m.vol (U j)) + av m p + a^2 + (av n g+a^2)/t := by
  let L := fun i => (p i+a^2)/load n U i
  let K := fun j => (g j+a^2)/(t*m.vol (U j))
  have b : ∀ j i, 2*f j i+2*a*z (U j i) ≤
      z (U j i)*(load n U i+L i) + z (U j i)*(t*m.vol (U j)+K j) := by
    intro j i
    by_cases u : U j i
    · have s : 0 < load n U i := by
        unfold load
        rw [mark]
        exact insidePositive n _ j u
      rw [z_yes u,one_mul,one_mul,mul_one]
      unfold L K
      linarith only [jointBound a s (mul_pos ht (insidePositive m _ i u)) (hp i) (hg j) (hc j i)]
    · rw [outside j i u,z_no u]
      ring_nf
      exact le_rfl
  have l := mon2 n m b
  have h : pair m (load n U) (fun i => load n U i + L i) ≤ energy m n U + av m p + a^2 := by
    unfold pair energy
    rw [←const m (a^2),←plus,←plus]
    apply mono; intro i
    unfold L
    linarith only [divPay (a:=load n U i) (add_nonneg (hp i) (sq_nonneg a))]
  have k : av n (fun j => m.vol (U j)*(t*m.vol (U j)+K j)) ≤
      t*rms n (fun j => m.vol (U j)) + (av n g+a^2)/t := by
    unfold rms
    rw [div_eq_mul_inv,←const n (a^2),←plus,←right,←left,←plus]
    apply mono; intro j
    unfold K
    have e := divPay (a:=m.vol (U j)) (div_nonneg (add_nonneg (hg j) (sq_nonneg a)) ht.le)
    simp only [div_eq_mul_inv,mul_inv_rev] at e ⊢
    linarith only [e]
  simp only [plus,left,mark] at l
  rw [transpose] at l
  simp only [right,mark] at l
  linarith only [l,h,k]
#print axioms jointAvg
variable {P Q : Row V Y} (Z : Sector P Q) {x w : ℝ}
lemma strictCombine (hx : 0 < x) (hw : 0 < w) (hs : x+w=1) :
    x*w^2*(2*av n (fun y => av m (rebate m n Z y)) - av m (tax m n Z)) ≤
    x*w^2*energy m n Q.U + x^2*w*rms n (width m Q) + w^3*rms n (yRoot n Z) -
      x^2*w^2*(tot m n Q)^2 := by
  have hg : ∀ y, 0 ≤ gap n (Z.H y) := fun _ => pos _ fun _ => pos _ fun _ => zn _
  have h := jointAvg m n Q.U (rebate m n Z) (tax m n Z) (fun y => gap n (Z.H y))
    (x*tot m n Q) (div_pos hx hw) (by
      intro i
      apply pos; intro b; apply pos; intro d; unfold charge
      exact mul_nonneg (zn _) (sub_nonneg.mpr (m.ub _))) hg (by
      intro y i h
      unfold rebate
      have e : ∀ b, ¬chosen (Z.S b y) (Q.U y) i := fun _ p => h p.1
      simp only [net,z_no (e _),zero_mul,const]) (by
      intro y i
      rw [add_comm]
      exact averageCost m n Z.T (fun b => Z.S b y) P.U (Q.U y) (Z.H y) i (Z.triple y))
  have rr : rms n (yRoot n Z) = av n (fun y => gap n (Z.H y)) := Graph.rootMass n Z.H
  rw [rr]
  unfold width tot at *
  field_simp at h
  rw [le_div_iff₀ (mul_pos hw hx)] at h
  linarith only [mul_le_mul_of_nonneg_left h hw.le,
    congrArg (fun a : ℝ => a*x^2*w^2*(av n (fun b => m.vol (Q.U b)))^2) hs]
#print axioms strictCombine
theorem strictOne (J : Front P) (hx : 0 < x) (hw : 0 < w) (hs : x+w=1) :
    localGain m n J Z x w ≤
      transfer m n x w Q - transfer m n x w P - 2*x*w*fee m n x w P -
      x^2*w^2*(tot m n Q)^2 - x*cost m (load n P.U) (xRoot m J) w x := by
  have h := frontBound m n J
  change forward m n J ≤ 2*pair m (load n P.U) (xRoot m J) - rms n (width m P)
    - 2*miss m n P - 2*holes m n P at h
  have a := strictCombine m n Z hx hw hs
  unfold localGain transfer fee back
  rw [exactCost]
  have e : rms m (load n P.U) = energy m n P.U := rfl
  rw [e]
  linarith only [a,mul_le_mul_of_nonneg_left h (show 0 ≤ x^2*w by positivity),
    mul_le_mul_of_nonneg_left (sameRow m n Z) (show 0 ≤ x*w^2 by positivity),
    mul_le_mul_of_nonneg_left (mixedRow m n Z) (show 0 ≤ x*w^2 by positivity)]

variable {R : Row V Y} (J : Front P) (K : Front Q) (I : Front R)
    (W : Sector Q R) (L : Sector R P)
theorem sharp (hx : 0 < x) (hw : 0 < w) (hs : x+w=1) (dx dy : ℝ) :
    9*(density m n J Z x w K I W L dx dy-5/9) ≤
    -x^2*w^2*((tot m n P)^2+(tot m n Q)^2+(tot m n R)^2)
    - 2*x*w*(fee m n x w P+fee m n x w Q+fee m n x w R) - x^3*dx-w^3*dy -
    x*(cost m (load n P.U) (xRoot m J) w x + cost m (load n Q.U) (xRoot m K) w x +
       cost m (load n R.U) (xRoot m I) w x) := by
  have h := strictOne m n Z J hx hw hs
  have k := strictOne m n W K hx hw hs
  have i := strictOne m n L I hx hw hs
  unfold localGain at h k i
  unfold density
  linarith only [h,k,i,congrArg (fun a : ℝ => a^3) hs]
end
end Shuttle
namespace Shuttle.Graph
open Cloth
variable {V Y Ω : Type} [Fintype V] [Fintype Y] (m : Mass V) (n : Mass Y)
    {G : Graph Ω} {A B C : V → Ω} {D F I : Y → Ω}
    (p : Pattern G A B C D) (q : Pattern G B C A F) (r : Pattern G C A B I)
theorem quantitative {x w : ℝ} (hx : 0 < x) (hw : 0 < w) (hs : x+w=1) :
    9*(total m n G A B C D F I x w-5/9) ≤
    -x^2*w^2*((tot m n (row p))^2+(tot m n (row q))^2+(tot m n (row r))^2)
    - 2*x*w*(fee m n x w (row p)+fee m n x w (row q)+fee m n x w (row r))
    - x^3*balance m G A B C - w^3*balance n G D F I := by
  rw [countAll m n p q r]
  apply le_trans (sharp m n (sector p q) (front p) (front q) (front r) (sector q r)
    (sector r p) hx hw hs _ _)
  apply sub_le_self
  apply mul_nonneg hx.le
  exact add_nonneg (add_nonneg (pos _ fun _ => sq_nonneg _) (pos _ fun _ => sq_nonneg _))
    (pos _ fun _ => sq_nonneg _)
#print axioms quantitative
