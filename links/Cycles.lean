import Arrows
open Budget
namespace Chord
variable {V : Type}
def gap (a : V → V → Prop) (i j : V) := ¬ a i j ∧ ¬ a j i
def wedge (a : V → V → Prop) (x y z : V) :=
  gap a x y ∧ gap a x z ∧ a y z
def mark (a : V → V → Prop) (y z u : V) :=
  ∃ x, wedge a x y z ∧ a x u
def rule (a : V → V → Prop) :=
  ∀ x y z u, wedge a x y z → a x u → a z u ∧ a u y
variable {a : V → V → Prop}

theorem blankFibre (R : rule a) {x t y z : V}
    (h : wedge a x y z) (g : wedge a t y z) : gap a x t :=
  ⟨fun e => g.1.1 (R x y z t h e).2, fun e => h.1.1 (R t y z x g e).2⟩

theorem exclusive (asym : ∀ i j, a i j → ¬a j i) (R : rule a)
    (y z u : V) (h : mark a y z u) (g : mark a z u y) : False := by
  obtain ⟨x,h,xu⟩ := h
  obtain ⟨t,g,ty⟩ := g
  have xt : gap a x t :=
    ⟨fun e => g.1.2 (R x y z t h e).1, fun e => h.2.1.1 (R t z u x g e).2⟩
  exact asym u y (R x y z u h xu).2 (R x t y u ⟨xt,h.1,ty⟩ xu).1

-- In a finite model y can be added to the independent fibre in L_x.
theorem extendFibre (R : rule a) (H : V → V → V → Prop)
    (zero : ∀ i j k, gap a i j → gap a i k → gap a j k → ¬ H i j k)
    (asym : ∀ i j, a i j → ¬a j i)
    {x y z : V} (h : wedge a x y z) (t s : V)
    (ht : wedge a t y z ∨ t = y) (hs : wedge a s y z ∨ s = y) :
    ¬ H x t s := by
  rcases ht with ht | rfl <;> rcases hs with hs | rfl
  · exact zero _ _ _ (blankFibre R h ht) (blankFibre R h hs) (blankFibre R ht hs)
  · exact zero _ _ _ (blankFibre R h ht) h.1 ht.1
  · exact zero _ _ _ h.1 (blankFibre R h hs) ⟨hs.1.2,hs.1.1⟩
  · have b : ¬a s s := fun e => asym s s e e
    exact zero _ _ _ h.1 h.1 ⟨b,b⟩

noncomputable section
open Classical Finset
def flag (p : Prop) : ℝ := if p then 1 else 0
variable [Fintype V]
def size (w : V → ℝ) (P : V → Prop) := avg w fun i => flag (P i)
lemma size_mono (w : V → ℝ) (pos : ∀ i, 0 ≤ w i) {P Q : V → Prop}
    (h : ∀ i, P i → Q i) : size w P ≤ size w Q := by
  apply mono w pos
  intro i
  by_cases g : P i
  · simp [flag,g,h i g]
  · simp [flag,g]; split <;> norm_num

theorem fibreCost (w : V → ℝ) (pos : ∀ i, 0 ≤ w i)
    (cap : ∀ x y z, wedge a x y z →
      size w (fun t => wedge a t y z) ≤ size w (a x)) (y z : V) :
    size w (fun x => wedge a x y z) ≤ size w (mark a y z) := by
  by_cases h : ∃ x, wedge a x y z
  · obtain ⟨x,h⟩ := h
    exact le_trans (cap x y z h) (size_mono w pos fun _ e => ⟨x,h,e⟩)
  · exact size_mono w pos fun i e => False.elim (h ⟨i,e⟩)

/-- Both triples are counted in one orientation only. -/
theorem packing (w : V → ℝ) (pos : ∀ i, 0 ≤ w i)
    (asym : ∀ i j, a i j → ¬a j i) (R : rule a)
    (cap : ∀ x y z, wedge a x y z →
      size w (fun t => wedge a t y z) ≤ size w (a x))
    (miss : V → V → V → Prop)
    (hit : ∀ y z u, mark a y z u → miss y z u)
    (cyc : ∀ y z u, miss y z u → miss z u y) :
    3 * tri w (fun x y z => flag (wedge a x y z)) ≤
      tri w (fun y z u => flag (miss y z u)) := by
  let F := fun y z u => flag (mark a y z u)
  have step : tri w (fun x y z => flag (wedge a x y z)) ≤ tri w F := by
    rw [← rotate w (fun x y z => flag (wedge a x y z))]
    rw [← rotate w (fun x y z => flag (wedge a y z x))]
    exact mono w pos fun y => mono w pos fun z => fibreCost w pos cap y z
  have priced (y z u : V) :
      F y z u + F z u y + F u y z ≤ flag (miss y z u) := by
    have e := exclusive asym R
    have l : flag (miss y z u) ≥ 0 := by unfold flag; split <;> norm_num
    unfold F
    by_cases h : mark a y z u
    · simp [flag,h,hit y z u h,show ¬mark a z u y from e y z u h,
        show ¬mark a u y z from fun g => e u y z g h]
    by_cases g : mark a z u y
    · simp [flag,h,g,cyc u y z (cyc z u y (hit z u y g)),show ¬mark a u y z from e z u y g]
    by_cases k : mark a u y z
    · simp [flag,h,g,k,cyc u y z (hit u y z k)]
    · simpa [flag,h,g,k] using l
  have d := mono w pos fun y => mono w pos fun z => mono w pos (priced y z)
  simp only [add w] at d
  have r := rotate w F
  have s := rotate w (fun y z u => F z u y)
  unfold tri at *
  linarith
end

#print axioms blankFibre
#print axioms exclusive
#print axioms extendFibre
#print axioms packing
end Chord

namespace Chord
open Budget.Dir
-- a,b,c encode 0→1, 1→2, 2→0 (with 'inn' for the reverse).
def cycle3 (a b c : Dir) : Bool :=
  (a == out && b == out && c == out) || (a == inn && b == inn && c == inn)
def candidate (a b c : Dir) : Bool :=
  2 ≤ 3 - [a,b,c].count blank &&
    !(source a (rev c) || source b (rev a) || source c (rev b))
def check4 (a b c d e f : Dir) : Bool :=
  let row := fun (P : Dir → Dir → Dir → Bool) =>
    [P a d (rev b), P a e (rev c), P b f (rev c), P d f (rev e)]
  !(row candidate).all id || !(row cycle3).any id
def each (p : Dir → Bool) := p out && p inn && p blank
set_option maxHeartbeats 8000000 in
theorem safe : (each fun a => each fun b => each fun c =>
    each fun d => each fun e => each fun f => check4 a b c d e f) = true := by
  decide +kernel

-- If a mixed link triangle with a missing transversal is neither
-- empty, an out-fork nor transitive, a noncycle violates mixed completeness.
def openCorner (a b c : Dir) :=
  mixed a (rev c) || mixed b (rev a) || mixed c (rev b)
def banned (a b c : Dir) :=
  (a == blank && b == blank && c == blank) ||
    source a (rev c) || source b (rev a) || source c (rev b)
theorem leaves (a b c : Dir) (h : openCorner a b c = false)
    (g : banned a b c = false) : cycle3 a b c = true := by
  cases a <;> cases b <;> cases c <;> first | decide | contradiction
#print axioms safe
#print axioms leaves
end Chord

namespace Chord
open Budget.Dir
def free (a b c : Dir) : Bool :=
  !(source a (rev c) || source b (rev a) || source c (rev b))
def blocker (a b c d e f : Dir) : Bool :=
  let row := fun (P : Dir → Dir → Dir → Bool) =>
    [P a d (rev b), P a e (rev c), P b f (rev c), P d f (rev e)]
  !(row free).all id || !(row cycle3).any id ||
    ((row cycle3).count true == 1 && (row oneArrow).any id)
set_option maxHeartbeats 12000000 in
theorem localCover : (each fun a => each fun b => each fun c =>
    each fun d => each fun e => each fun f => blocker a b c d e f) = true := by
  decide +kernel
#print axioms localCover
end Chord
