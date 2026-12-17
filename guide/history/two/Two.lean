import Std
namespace Two
variable {V : Type}

/-- An edge table on types. Repeated arguments are allowed. -/
structure Table (V : Type) where
  h : V → V → V → Prop
  swap : ∀ a b c, h a b c → h b a c
  rot : ∀ a b c, h a b c → h b c a
  tetra : ∀ a b c d, h a b c → h a b d → h a c d → h b c d → False

namespace Table
variable (T : Table V)
def arc (x y : V) := T.h x x y
def gap (x y : V) := ¬T.arc x y ∧ ¬T.arc y x
def cone (x y z : V) :=
  T.gap x y ∧ ¬T.arc x z ∧ ¬T.arc y z ∧ T.h x y z
def single (x y z : V) :=
  T.gap x y ∧ T.arc x z ∧ ¬T.arc y z ∧ ¬T.h x y z

/-- The ten face bits at (x,x,y,y,z) in lexicographic order. -/
def word (x y z : V) (a b c d e f g h i j : Prop) :=
  (T.h x x y ↔ a) ∧ (T.h x x y ↔ b) ∧ (T.h x x z ↔ c) ∧
  (T.h x y y ↔ d) ∧ (T.h x y z ↔ e) ∧ (T.h x y z ↔ f) ∧
  (T.h x y y ↔ g) ∧ (T.h x y z ↔ h) ∧ (T.h x y z ↔ i) ∧ (T.h y y z ↔ j)
theorem cone_word (x y z : V) : T.cone x y z ↔
    T.word x y z False False False False True True False True True False := by
  have a : T.h x y y ↔ T.h y y x := ⟨T.rot _ _ _,fun e => T.rot _ _ _ (T.rot _ _ _ e)⟩
  simp [cone, word, gap, arc, a]
  constructor
  · rintro ⟨⟨a,b⟩,c,d,e⟩
    exact ⟨a,c,b,e,b,e,d⟩
  · rintro ⟨a,c,b,e,_,_,d⟩
    exact ⟨⟨a,b⟩,c,d,e⟩
theorem single_word (x y z : V) : T.single x y z ↔
    T.word x y z False False True False False False False False False False := by
  have a : T.h x y y ↔ T.h y y x := ⟨T.rot _ _ _,fun e => T.rot _ _ _ (T.rot _ _ _ e)⟩
  simp [single, word, gap, arc, a]
  constructor
  · rintro ⟨⟨a,b⟩,c,d,e⟩
    exact ⟨a,c,b,e,b,e,d⟩
  · rintro ⟨a,c,b,e,_,_,d⟩
    exact ⟨⟨a,b⟩,c,d,e⟩

theorem loop (x : V) : ¬T.arc x x :=
  fun e => T.tetra x x x x e e e e
theorem asym (x y : V) (e : T.arc x y) : ¬T.arc y x :=
  fun f => T.tetra x x y y e e (T.rot _ _ _ (T.rot _ _ _ f)) (T.rot _ _ _ (T.rot _ _ _ f))
theorem gap_symm {x y : V} (e : T.gap x y) : T.gap y x := ⟨e.2,e.1⟩
theorem no_source {x y z : V} (e : T.h x y z) (f : T.arc x y) (g : T.arc x z) : False :=
  T.tetra x x y z f g e e

def allowed (x y z : V) :=
  ¬(T.gap x y ∧ T.gap y z ∧ T.gap z x) ∧
  ¬(T.arc x y ∧ T.arc x z) ∧ ¬(T.arc y z ∧ T.arc y x) ∧ ¬(T.arc z x ∧ T.arc z y)

variable (hc : ∀ x y z, ¬T.cone x y z) (hs : ∀ x y z, ¬T.single x y z)
include hc in
theorem cover {x y z : V} (e : T.h x y z) : T.allowed x y z := by
  refine ⟨?_,fun h => T.no_source e h.1 h.2,
    fun h => T.no_source (T.rot _ _ _ e) h.1 h.2,
    fun h => T.no_source (T.rot _ _ _ (T.rot _ _ _ e)) h.1 h.2⟩
  exact fun h => hc x y z ⟨h.1,h.2.2.2,h.2.1.1,e⟩

include hc hs in
theorem trans {x y z : V} (a : T.gap x y) (b : T.gap y z) : T.gap x z := by
  constructor
  · intro d
    have e : T.h x y z := Classical.byContradiction (fun h => hs x y z ⟨a,d,b.1,h⟩)
    exact hc y z x ⟨b,a.2,T.asym _ _ d,T.rot _ _ _ e⟩
  · intro d
    have e : T.h z y x := Classical.byContradiction
      (fun h => hs z y x ⟨T.gap_symm b,d,a.2,h⟩)
    exact hc y x z ⟨T.gap_symm a,b.1,T.asym _ _ d,T.rot _ _ _ e⟩
include hc hs in
theorem parts : Equivalence T.gap :=
  ⟨fun x => ⟨T.loop x,T.loop x⟩, fun a => T.gap_symm a,
    fun a b => T.trans hc hs a b⟩
include hs in
theorem path {x y z : V} (a : T.arc x y) (b : T.arc y z) (c : T.gap x z) :
    T.h x y z := by
  have e : T.h x z y := Classical.byContradiction
    (fun h => hs x z y ⟨c,a,T.asym _ _ b,h⟩)
  exact T.rot _ _ _ (T.swap _ _ _ e)
include hs in
theorem no_square {w x y z : V} (a : T.arc w x) (b : T.arc x y)
    (c : T.arc y z) (d : T.arc z w) (u : T.gap w y) (v : T.gap x z) : False := by
  exact T.tetra w x y z (T.path hs a b u)
    (T.rot _ _ _ (T.path hs d a (T.gap_symm v)))
    (T.rot _ _ _ (T.rot _ _ _ (T.path hs c d (T.gap_symm u)))) (T.path hs b c v)
#print axioms cone_word
#print axioms single_word
#print axioms parts
#print axioms no_square
#print axioms cover
end Table
end Two
