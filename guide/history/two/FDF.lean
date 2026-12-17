import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/- Every pair is encoded by 0 (absent), 1 (forward), or 2 (backward).
   Inputs to the three-vertex functions follow the cycle xy,yz,zx. -/
namespace FDF
abbrev Dir := Fin 3
def gap (a : Dir) : ℤ := if a=0 then 1 else 0
def send (a : Dir) : ℤ := if a=1 then 1 else 0
def single (a b c : Dir) : ℤ := if gap a + gap b + gap c = 2 then 1 else 0
def good (a b c : Dir) : ℤ :=
  if gap a + gap b + gap c ≤ 1 ∧ ¬(a=1 ∧ c=2) ∧ ¬(b=1 ∧ a=2) ∧ ¬(c=1 ∧ b=2) then 1 else 0
theorem local_count : ∀ a b c : Dir,
    3*good a b c + 2*single a b c +
      (gap a*gap (-c)+3*send a*send (-c)) +
      (gap b*gap (-a)+3*send b*send (-a)) +
      (gap c*gap (-b)+3*send c*send (-b)) = 3 := by decide
theorem square_obstruction : ∀ a b c d e f : Dir,
    good a d (-b) = 1 → good a e (-c) = 1 → good b f (-c) = 1 → good d f (-e) = 1 →
    ((a=1 ∧ d=1 ∧ f=1 ∧ c=2 ∧ b=0 ∧ e=0) ∨
     (a=1 ∧ e=1 ∧ f=2 ∧ b=2 ∧ c=0 ∧ d=0) ∨
     (b=1 ∧ d=2 ∧ e=1 ∧ c=2 ∧ a=0 ∧ f=0) ∨
     (a=2 ∧ d=2 ∧ f=2 ∧ c=1 ∧ b=0 ∧ e=0) ∨
     (a=2 ∧ e=2 ∧ f=1 ∧ b=1 ∧ c=0 ∧ d=0) ∨
     (b=2 ∧ d=1 ∧ e=2 ∧ c=1 ∧ a=0 ∧ f=0)) := by
  set_option maxRecDepth 8000 in
    set_option maxHeartbeats 8000000 in decide +kernel
variable {V : Type} [Fintype V]
def total (f : V → V → V → ℤ) := ∑ x, ∑ y, ∑ z, f x y z
def cent (D : V → V → Dir) (x y z : V) :=
  gap (D x y)*gap (D x z) + 3*send (D x y)*send (D x z)
def score (D : V → V → Dir) (f : Dir → Dir → Dir → ℤ) :=
  total (fun x y z => f (D x y) (D y z) (D z x))
def deg (D : V → V → Dir) (f : Dir → ℤ) (x : V) := ∑ y, f (D x y)
def squares (D : V → V → Dir) (f : Dir → ℤ) := ∑ x, (deg D f x)^2

lemma cycle (f : V → V → V → ℤ) :
    total (fun x y z => f y z x) = total f := by
  unfold total
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
lemma centered (D : V → V → Dir) :
    total (cent D) = squares D gap + 3*squares D send := by
  simp only [total,cent,squares,deg,pow_two,Finset.mul_sum,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  ring

theorem count (D : V → V → Dir) (rev : ∀ x y, D y x = -D x y) :
    3 * score D good + 2 * score D single + 3 * squares D gap +
      9 * squares D send = 3*(Fintype.card V:ℤ)^3 := by
  let F := cent D
  have e : total (fun x y z => 3*good (D x y) (D y z) (D z x)
      + 2*single (D x y) (D y z) (D z x)
      + F x y z + F y z x + F z x y) = 3*(Fintype.card V:ℤ)^3 := by
    have eq (x y z : V) := local_count (D x y) (D y z) (D z x)
    have aux (x y z : V) : 3*good (D x y) (D y z) (D z x)
        + 2*single (D x y) (D y z) (D z x) + F x y z + F y z x + F z x y = 3 := by
      simpa only [F,cent,←rev z x,←rev x y,←rev y z] using eq x y z
    simp only [total,aux,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  have a := cycle F
  have b := cycle (fun x y z => F y z x)
  have c : total F = _ := centered D
  simp only [score,total,Finset.mul_sum,Finset.sum_add_distrib] at a b c e ⊢
  linarith

theorem boundary (n m b e sb sd : ℤ) (h : 3*e+2*b+3*sb+9*sd=3*n^3) :
    5*n^4-9*n*e =
    6*n*b+9*(n*sb-(n^2-2*m)^2)+27*(n*sd-m^2)
    - 2*n^2*(n^2-3*m) + 7*(n^2-3*m)^2 := by
  linarith only [congrArg (fun t : ℤ => 3*n*t) h]
#print axioms square_obstruction
#print axioms count
#print axioms boundary
end FDF

namespace FDF
variable {V : Type} [Fintype V]
def arcs (D : V → V → Dir) := ∑ x, deg D send x

theorem gap_total (D : V → V → Dir) (rev : ∀ x y, D y x = -D x y) :
    ∑ x, deg D gap x = (Fintype.card V:ℤ)^2 - 2*arcs D := by
  have p : ∀ a : Dir, gap a + send a + send (-a) = 1 := by decide
  have h (x y : V) : gap (D x y) + send (D x y) + send (D y x) = 1 := by
    rw [rev x y]; exact p _
  have e := congrArg (fun f : V → V → ℤ => ∑ x, ∑ y, f x y)
    (show (fun x y => gap (D x y) + send (D x y) + send (D y x)) =
      (fun _ _ => (1:ℤ)) from funext fun x => funext (h x))
  have j : (∑ x, ∑ y, send (D y x)) = ∑ x, ∑ y, send (D x y) := by
    rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,nsmul_eq_mul] at e
  unfold arcs deg
  linarith

theorem dispersion (f : V → ℤ) :
    0 ≤ (Fintype.card V:ℤ)*(∑ x, (f x)^2) - (∑ x, f x)^2 := by
  have hh : 0 ≤ ∑ x, ∑ y, (f x ^ 2 - 2*f x*f y + f y^2) := by
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
    nlinarith [sq_nonneg (f x-f y)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum,←Finset.sum_mul] at hh
  linarith

theorem necessary (D : V → V → Dir) (rev : ∀ x y, D y x = -D x y)
    (excess : 5*(Fintype.card V:ℤ)^3 < 9*score D good)
    (hn : 0 < (Fintype.card V:ℤ)) :
    let n : ℤ := Fintype.card V
    let X := n^2-3*arcs D
    0 < X ∧ 7*X < 2*n^2 ∧ 6*n*score D single < X*(2*n^2-7*X) := by
  let n : ℤ := Fintype.card V
  let X := n^2-3*arcs D
  have g := dispersion (deg D gap)
  rw [gap_total D rev] at g
  have s := dispersion (deg D send)
  have z := boundary n (arcs D) _ _ _ _ (count D rev)
  have q := mul_lt_mul_of_pos_left excess hn
  have a : 6*n*score D single < X*(2*n^2-7*X) := by
    unfold X n at *
    unfold arcs squares at *
    linarith
  have b : 0 ≤ score D single := by
    unfold score total
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun k _ => ?_
    exact (show ∀ a b c : Dir, 0 ≤ single a b c by decide) _ _ _
  have c : 0 ≤ 6*n*score D single := mul_nonneg (mul_nonneg (by decide) hn.le) b
  refine ⟨?_,?_,a⟩
  · apply lt_of_not_ge
    intro h
    have ht : X ≤ 0 := h
    have := mul_nonpos_of_nonpos_of_nonneg ht
      (show 0 ≤ 2*n^2-7*X by nlinarith [sq_nonneg n])
    exact (not_lt_of_ge this) (lt_of_le_of_lt c a)
  · apply lt_of_not_ge
    intro h
    have ht : 2*n^2 ≤ 7*X := h
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ X by nlinarith [sq_nonneg n])
      (show 2*n^2-7*X ≤ 0 by linarith)
    exact (not_lt_of_ge this) (lt_of_le_of_lt c a)
#print axioms necessary
end FDF
