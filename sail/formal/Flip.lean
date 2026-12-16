import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A local-search obstruction for ordinary distinct-vertex triples.
    Each vertex has a colour; vertices of one colour need not be equal.
    Triples removed from a simple 3-graph are represented by unordered finsets. -/
namespace Flip
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

abbrev C := Fin 3
def step (x : C) : C := if x = 0 then 1 else if x = 1 then 2 else 0

def face (x y z : C) : Bool :=
  if x == y then z == step x
  else if x == z then y == step x
  else if y == z then x == step y
  else true

def safe {α : Type} (H : α → α → α → Bool) :=
    ∀ x y z t, (H x y z && H x y t && H x z t && H y z t) = false

theorem oldSafe : safe face := by unfold safe; decide +kernel
theorem oldSym : ∀ x y z : C,
    face x y z = face y x z ∧ face x y z = face y z x := by decide +kernel

def missingColour (x y z : C) : C :=
  if x == y || x == z then step x else step y

theorem witness : ∀ x y z : C, face x y z = false → ∃ t : C,
    t ≠ x ∧ t ≠ y ∧ t ≠ z ∧ face x y t ∧ face x z t ∧ face y z t := by
  intro x y z h
  refine ⟨missingColour x y z, ?_⟩
  revert h z y x
  decide +kernel

variable {V : Type} [DecidableEq V]

def legal (H : Finset V → Prop) :=
  ∀ x y z t : V, x ≠ y → x ≠ z → y ≠ z → t ≠ x → t ≠ y → t ≠ z →
    H {x,y,z} → H {x,y,t} → H {x,z,t} → H {y,z,t} → False

/-- Arbitrary simultaneous changes are allowed. If some previously absent
triple is present at the end, at least m distinct old triples are gone. -/
theorem barrier (col : V → C) (m : ℕ)
    (large : ∀ i, ∃ W : Finset V, m ≤ W.card ∧ ∀ t ∈ W, col t = i)
    (H : Finset V → Prop) (free : legal H) (R : Finset (Finset V))
    (loss : ∀ i j k : V, i ≠ j → k ≠ i → k ≠ j →
      face (col i) (col j) (col k) → ¬ H {i,j,k} → ({i,j,k} : Finset V) ∈ R)
    {x y z : V} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (old : face (col x) (col y) (col z) = false) (new : H {x,y,z}) :
    m ≤ R.card := by
  classical
  obtain ⟨i,hx,hy,hz,a,b,c⟩ := witness _ _ _ old
  obtain ⟨W,sz,same⟩ := large i
  have outside (t : V) (ht : t ∈ W) : t ≠ x ∧ t ≠ y ∧ t ≠ z :=
    ⟨fun h => hx ((same t ht).symm.trans (congrArg col h)),
     fun h => hy ((same t ht).symm.trans (congrArg col h)),
     fun h => hz ((same t ht).symm.trans (congrArg col h))⟩
  have find (t : V) (ht : t ∈ W) :
      ∃ S ∈ R, t ∈ S ∧ ∀ u ∈ S, u = x ∨ u = y ∨ u = z ∨ u = t := by
    obtain ⟨tx,ty,tz⟩ := outside t ht
    rw [← same t ht] at a b c
    by_cases p : H {x,y,t}
    · by_cases q : H {x,z,t}
      · refine ⟨{y,z,t},loss y z t yz ty tz c (free x y z t xy xz yz tx ty tz new p q),
          by simp, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine ⟨{x,z,t},loss x z t xz tx tz b q,by simp,?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · refine ⟨{x,y,t},loss x y t xy tx ty a p,by simp,?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  choose! S hs using find
  refine sz.trans (Finset.card_le_card_of_injOn S (fun t ht => (hs t ht).1) ?_)
  intro u hu v hv eq
  have mem := (hs u hu).2.1
  rw [eq] at mem
  obtain ⟨ux,uy,uz⟩ := outside u hu
  exact (((hs v hv).2.2 u mem).resolve_left ux |>.resolve_left uy).resolve_left uz

-- Split exactly two A vertices off as colour 3, still in the old A class.
abbrev K := Fin 4
def base (i : K) : C := if i = 3 then 0 else ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
def before (i j k : K) := face (base i) (base j) (base k)
def after (i j k : K) : Bool :=
  if i == 3 && j == 3 then k == 0
  else if i == 3 && k == 3 then j == 0
  else if j == 3 && k == 3 then i == 0
  else before i j k

theorem newSafe : safe after := by unfold safe; decide +kernel
theorem newSym : ∀ i j k : K,
    after i j k = after j i k ∧ after i j k = after j k i := by decide +kernel

def marked (i j k c : K) : Bool :=
  (i == 3 && j == 3 && k == c) || (i == 3 && k == 3 && j == c) ||
  (j == 3 && k == 3 && i == c)

theorem changes : ∀ i j k : K,
    (before i j k && !after i j k) = marked i j k 1 ∧
    (!before i j k && after i j k) = marked i j k 0 := by decide +kernel

theorem gain (m : ℕ) (hm : 2 ≤ m) : 3*m-2 = m+(2*m-2) ∧ 0 < 2*m-2 := by omega

-- Twice the number of faces in the three parts of sizes a,b,c.
def count2 (a b c : ℤ) :=
  2*a*b*c + a*(a-1)*b + b*(b-1)*c + c*(c-1)*a
theorem count (m : ℤ) :
    count2 (3*m) m (2*m) = 35*m^3-11*m^2 ∧
    count2 (2*m) (2*m) (2*m) = 40*m^3-12*m^2 := by
  constructor <;> unfold count2 <;> ring

theorem worse (m : ℤ) (hm : 1 ≤ m) :
    count2 (3*m) m (2*m) < count2 (2*m) (2*m) (2*m) := by
  rw [(count m).1, (count m).2]
  nlinarith [mul_pos (show 0 < 5*m-1 by omega) (show 0 < m^2 by nlinarith)]

-- Two faces through AB force at least one of ACD, BCD to be absent.
def ind (x : Bool) : ℕ := if x then 1 else 0
theorem pair : ∀ p q r s : Bool, (p && q && r && s) = false →
    ind r + ind s + ind p * ind q ≤ 2 := by decide +kernel

theorem incident (n d f : ℕ)
    (h : 2*f + d*(d-1) ≤ 2*(n*(n-1)) + 2*d) :
    f ≤ n*(n-1)+1 := by
  have edge : 2*d ≤ d*(d-1)+2 := by
    cases d with
    | zero => decide
    | succ m =>
      rw [Nat.succ_sub_one]
      cases m with
      | zero => decide
      | succ k => nlinarith
  omega

#print axioms pair
#print axioms incident
#print axioms oldSafe
#print axioms oldSym
#print axioms witness
#print axioms barrier
#print axioms newSafe
#print axioms newSym
#print axioms changes
#print axioms gain
#print axioms count
#print axioms worse
end Flip
