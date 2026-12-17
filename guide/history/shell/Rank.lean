import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
namespace Rank
open Finset
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V] [DecidableEq V]
def rect (p : V → V → ℝ) (A B : Finset V) := ∑ i ∈ A, ∑ j ∈ B, p i j
def mass (w : V → ℝ) (A : Finset V) := ∑ i ∈ A, w i
lemma swap (p : V → V → ℝ) (A B : Finset V) (h : ∀ i j, p i j = p j i) :
    rect p A B = rect p B A := by
  unfold rect
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => h i j
lemma split (p : V → V → ℝ) (A B : Finset V) (h : Disjoint A B)
    (e : ∀ i j, p i j = p j i) :
    rect p (A∪B) (A∪B) = rect p A A + 2*rect p A B + rect p B B := by
  have t := swap p A B e
  unfold rect at *
  simp_rw [sum_union h,sum_add_distrib]
  linarith
lemma mono {p : V → V → ℝ} (hp : ∀ i j, 0 ≤ p i j)
    {A B : Finset V} (h : A ⊆ B) : rect p A A ≤ rect p B B := by
  apply le_trans (b := rect p A B)
  · exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg h fun j _ _ => hp i j
  · exact sum_le_sum_of_subset_of_nonneg h fun i _ _ => sum_nonneg fun j _ => hp i j
lemma box {p : V → V → ℝ} {w : V → ℝ} (A B : Finset V)
    (h : ∀ i ∈ A, ∀ j ∈ B, p i j ≤ w i*w j) :
    rect p A B ≤ mass w A*mass w B := by
  unfold rect mass
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  rw [mul_sum]
  exact sum_le_sum (h i hi)
structure Board (V : Type) [Fintype V] where
  w : V → ℝ
  t : V → ℝ
  p : V → V → ℝ
  wn : ∀ i, 0 ≤ w i
  tn : ∀ i, 0 ≤ t i
  pn : ∀ i j, 0 ≤ p i j
  sym : ∀ i j, p i j = p j i
  cap : ∀ i j, p i j ≤ w i*w j
  row : ∀ i, ∑ j, p i j = w i*t i

namespace Board
variable (G : Board V)
def q (i j : V) := G.p i j / max (G.t i) (G.t j)
def F (a : ℝ) (i j : V) := G.q i j * min a (max (G.t i) (G.t j))
def L (a : ℝ) (i j : V) := G.p i j * a / min (G.t i) (G.t j)
lemma symF (a : ℝ) (i j : V) : G.F a i j = G.F a j i := by
  unfold F q
  rw [G.sym i j,max_comm]
lemma symL (a : ℝ) (i j : V) : G.L a i j = G.L a j i := by
  unfold L
  rw [G.sym i j,min_comm]
lemma mn (A : Finset V) : 0 ≤ mass G.w A := sum_nonneg fun i _ => G.wn i

lemma Lcap {a : ℝ} {i j : V} (ha : 0 ≤ a) (hi : a < G.t i) (hj : a < G.t j) :
    G.L a i j ≤ G.w i*G.w j := by
  apply le_trans _ (G.cap i j)
  unfold L
  exact (div_le_iff₀ (lt_min (ha.trans_lt hi) (ha.trans_lt hj))).mpr
    (mul_le_mul_of_nonneg_left (le_min hi.le hj.le) (G.pn i j))

lemma high {a : ℝ} (ha : 0 ≤ a) (T : Finset V) (hh : ∀ i ∈ T, a < G.t i)
    (ht : a ≤ mass G.w T) : rect (G.L a) T T ≤ 2*a*mass G.w T-a^2 := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl|hn
    · simp [mass] at ht
      simp [mass,rect,ht.antisymm ha]
    obtain ⟨i,hi,hmin⟩ := T.exists_min_image G.t hn
    let R := T.erase i
    have sub : R ⊆ T := erase_subset i T
    have dis : Disjoint ({i} : Finset V) R := by simp [R]
    have U : ({i} : Finset V) ∪ R = T := by ext j; by_cases h : j=i <;> simp [R,h,hi]
    have em : mass G.w T = G.w i + mass G.w R := by
      rw [←U]; simp [mass,sum_union dis]
    have ep : rect (G.L a) T T = G.L a i i + 2*rect (G.L a) {i} R + rect (G.L a) R R := by
      rw [←U,split _ _ _ dis (G.symL a)]
      simp [rect]
    have ti := hh i hi
    have hp : rect (G.L a) {i} T ≤ G.w i * a := by
      unfold rect
      rw [sum_singleton]
      have h : (∑ j ∈ T, G.L a i j) = (∑ j ∈ T, G.p i j)*a/G.t i := by
        rw [div_eq_mul_inv,sum_mul,sum_mul]
        apply sum_congr rfl
        intro j hj
        simp [L,min_eq_left (hmin j hj),div_eq_mul_inv]
      rw [h,div_le_iff₀ (ha.trans_lt ti)]
      have l : (∑ j ∈ T, G.p i j) ≤ G.w i*G.t i := by
        rw [← G.row i]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => G.pn i j
      linarith [mul_le_mul_of_nonneg_right l ha]
    have eq : rect (G.L a) {i} T = G.L a i i + rect (G.L a) {i} R := by
      rw [←U];simp [rect,sum_union dis]
    have rr := fun j (hj : j ∈ R) => hh j (sub hj)
    rw [ep,em]
    rcases le_total a (mass G.w R) with h|h
    · have nh : 0 ≤ G.L a i i := div_nonneg (mul_nonneg (G.pn i i) ha)
        (le_min (G.tn i) (G.tn i))
      linarith [ih R (erase_ssubset hi) rr h]
    · have r1 : rect (G.L a) {i} R ≤ G.w i * mass G.w R := by
        have b := box (p:=G.L a) (w:=G.w) {i} R (fun j hj k hk =>
          G.Lcap ha (by rw [mem_singleton.mp hj];exact ti) (rr k hk))
        simpa [mass] using b
      have r2 := box (p:=G.L a) (w:=G.w) R R (fun j hj k hk => G.Lcap ha (rr j hj) (rr k hk))
      rw [em] at ht
      linarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h)]

def part (a : ℝ) (i j : V) := G.p i j * a / G.t i
lemma identity {a : ℝ} (ha : 0 ≤ a) (T R : Finset V) (h : Disjoint T R)
    (e : T ∪ R = univ) (ht : ∀ i ∈ T, a < G.t i) (hr : ∀ i ∈ R, G.t i ≤ a) :
    rect (G.F a) univ univ = rect G.p R R + 2*a*mass G.w T - rect (G.L a) T T := by
  have low : rect (G.F a) R R = rect G.p R R := by
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    unfold F q
    rw [min_eq_right (max_le (hr i hi) (hr j hj))]
    by_cases k : max (G.t i) (G.t j) = 0
    · have z : G.t i = 0 := le_antisymm ((le_max_left _ _).trans k.le) (G.tn i)
      have l : G.p i j ≤ ∑ u, G.p i u :=
        single_le_sum (f:=G.p i) (fun u _ => G.pn i u) (mem_univ _)
      rw [G.row,z,mul_zero] at l
      simp [l.antisymm (G.pn i j)]
    · exact div_mul_cancel₀ _ k
  have mix : rect (G.F a) T R = rect (G.part a) T R := by
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    unfold F q part
    rw [max_eq_left ((hr j hj).trans (ht i hi).le),min_eq_left (ht i hi).le]
    ring
  have self : rect (G.F a) T T + rect (G.L a) T T = 2*rect (G.part a) T T := by
    have d : rect (fun i j => G.part a j i) T T = rect (G.part a) T T := by
      unfold rect
      rw [sum_comm]
    rw [two_mul,←d]
    conv_rhs => lhs; rw [d]
    unfold rect
    rw [←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    unfold F L q part
    dsimp only
    rw [G.sym j i,min_eq_left ((ht i hi).le.trans (le_max_left _ _))]
    rcases le_total (G.t i) (G.t j) with l|l
    · rw [min_eq_left l,max_eq_right l];ring
    · rw [min_eq_right l,max_eq_left l];ring
  have tot : rect (G.part a) T T + rect (G.part a) T R = mass G.w T*a := by
    unfold rect mass
    rw [sum_mul,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [←sum_union h,e]
    simp only [part,div_eq_mul_inv,←sum_mul,G.row]
    have h0 := (ha.trans_lt (ht i hi)).ne'
    field_simp
    ring
  have s := split (G.F a) T R h (G.symF a)
  rw [e] at s
  linarith

theorem threshold (A : Finset V) :
    rect G.p A A ≤ rect (G.F (mass G.w A)) univ univ := by
  let a := mass G.w A
  have ha := G.mn A
  let T := univ.filter fun i => a < G.t i
  let R := univ.filter fun i => ¬ a < G.t i
  have dis : Disjoint T R := disjoint_filter_filter_neg _ _ _
  have e : T ∪ R = univ := filter_union_filter_neg_eq _ _
  have ht : ∀ i ∈ T, a < G.t i := fun i hi => (mem_filter.mp hi).2
  have hr : ∀ i ∈ R, G.t i ≤ a := fun i hi => le_of_not_gt (mem_filter.mp hi).2
  rw [G.identity ha T R dis e ht hr]
  rcases le_total a (mass G.w T) with h | h
  · have z : 0 ≤ rect G.p R R :=
      sum_nonneg fun i _ => sum_nonneg fun j _ => G.pn i j
    linarith [G.high ha T ht h,box A A (fun i _ j _ => G.cap i j)]
  let X := A ∩ T
  let Y := A ∩ R
  have ex : X ∪ Y = A := by rw [show X ∪ Y = A ∩ (T ∪ R) from (inter_union_distrib_left ..).symm,e,inter_univ]
  have dx : Disjoint X Y := dis.mono (inter_subset_right ..) (inter_subset_right ..)
  have mx : mass G.w X + mass G.w Y = a := by unfold mass; rw [←sum_union dx,ex];rfl
  have xs : mass G.w X ≤ mass G.w T :=
    sum_le_sum_of_subset_of_nonneg (inter_subset_right ..) fun i _ _ => G.wn i
  have ls := box (p:=G.L a) (w:=G.w) T T (fun i hi j hj => G.Lcap ha (ht i hi) (ht j hj))
  have r := split G.p X Y dx G.sym
  rw [ex] at r
  change rect G.p A A ≤ rect G.p R R + 2*a*mass G.w T - rect (G.L a) T T
  have rm : rect G.p Y Y ≤ rect G.p R R := mono G.pn (inter_subset_right ..)
  have pos := mul_nonneg (sub_nonneg.mpr xs)
    (show 0 ≤ 2*a-mass G.w T-mass G.w X by linarith)
  linarith [box X X (fun i _ j _ => G.cap i j), box X Y (fun i _ j _ => G.cap i j),
    congrArg (fun z => z * mass G.w X) mx]
#print axioms threshold
end Board
end
end Rank
