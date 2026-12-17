import Shuttle
namespace Shuttle
noncomputable section
open Cloth
open scoped Classical
variable {V Y Ω : Type} [Fintype V] [Fintype Y]
structure Graph (Ω : Type) where
  E : Ω → Ω → Ω → Prop
  sym : ∀ {a b c}, E a b c → E b a c
  rot : ∀ {a b c}, E a b c → E b c a
  free : ∀ {a b c d}, E a b c → E a b d → E a c d → E b c d → False
namespace Graph
variable (G : Graph Ω)
structure Pattern (A B C : V → Ω) (D : Y → Ω) where
  U : Y → V → Prop
  aa : ∀ b i j, ¬G.E (A i) (A j) (D b)
  bb : ∀ b i j, G.E (B i) (B j) (D b)
  cc : ∀ b i j, G.E (C i) (C j) (D b) → U b i ∨ U b j
  loopU : ∀ b i, U b i → G.E (C i) (C i) (D b)
  ac : ∀ b i j, G.E (A i) (C j) (D b) → ¬U b j
  bc : ∀ b i j, G.E (B i) (C j) (D b) → U b j

variable {G} {A B C : V → Ω} {D F I : Y → Ω}
variable (p : Pattern G A B C D) (q : Pattern G B C A F)
def row : Row V Y :=
  ⟨p.U,fun b i j => G.E (A i) (B j) (D b),fun b i j => G.E (A i) (C j) (D b)⟩
def front : Front (row p) where
  bb := fun b i j => G.E (B i) (B j) (D b)
  bc := fun b i j => G.E (B i) (C j) (D b)
  cc := fun b i j => G.E (C i) (C j) (D b)
  H := fun v i j => G.E (B i) (B j) (C v)
  AC := p.ac
  BC := p.bc
  CC := p.cc
  bill := fun y _ i j h k l => G.free l (p.bb y i j) h k
def sector : Sector (row p) (row q) where
  T := fun b d => ⟨fun i => G.E (A i) (D b) (D d),fun i => G.E (B i) (D b) (D d),
    fun i => G.E (C i) (D b) (D d)⟩
  S := fun b y => ⟨fun i => G.E (A i) (D b) (F y),fun i => G.E (B i) (D b) (F y),
    fun i => G.E (C i) (D b) (F y)⟩
  H := fun y b d => G.E (D b) (D d) (F y)
  noB := fun b d i h => G.free (p.bb b i i) (p.bb d i i) h h
  noC := fun b d i h u v => G.free (p.loopU b i u) (p.loopU d i v) h h
  noD := fun _ _ _ _ h k l m => G.free l m h k
  noM := fun b y i h u => G.free (p.loopU b i u) (q.bb y i i) h h
  noR := fun _ _ _ _ h k l m => G.free l (G.sym m) h k
  triple := fun _ _ _ h _ => ⟨fun a b c => G.free a b c h,fun a b c => G.free a b c h⟩

variable (m : Mass V) (n : Mass Y)
def absent (G : Graph Ω) (A B C : V → Ω) :=
  av m fun k => gap m (fun i j => G.E (A i) (B j) (C k))
lemma absent_nn (G : Graph Ω) (A B C : V → Ω) : 0 ≤ absent m G A B C :=
  pos _ (fun _ => pos _ fun _ => pos _ fun _ => zn _)
def delta (G : Graph Ω) (A B C : V → Ω) :=
  absent m G B B C + absent m G C C A + absent m G A A B + 2*absent m G A B C
lemma rootMass (E : V → V → V → Prop) :
    rms m (fun k => Real.sqrt (gap m (E k))) = av m (fun k => gap m (E k)) := by
  apply cong
  intro k
  exact Real.sq_sqrt (pos _ fun _ => pos _ fun _ => zn _)
omit [Fintype Y] in
lemma xMissing : rms m (xRoot m (front p)) = absent m G B B C := by
  exact rootMass m (front p).H
omit [Fintype V] in
lemma yMissing : rms n (yRoot n (sector p q)) = absent n G D D F := by
  exact rootMass n (sector p q).H

variable (r : Pattern G C A B I)
def value (x w : ℝ) :=
  (x^3*(5-delta m G A B C) +
   x^2*w*(15+forward m n (front p)+forward m n (front q)+forward m n (front r)) +
   x*w^2*(15+back m n (sector p q)+back m n (sector q r)+back m n (sector r p)) +
   w^3*(5-delta n G D F I))/9
theorem graphBound {x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (s : x+w=1)
    (budget : 0 ≤ fee m n x w (row p)+fee m n x w (row q)+fee m n x w (row r)) :
    value p q m n r x w ≤ 5/9 := by
  have h := fiveNinths m n (front p) (sector p q) x w (front q) (front r) (sector q r)
    (sector r p) hx hw s budget (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (absent_nn m G A B C))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (absent_nn n G D F I))
  unfold density at h
  simp only [xMissing,yMissing] at h
  unfold value delta
  linarith only [h]
theorem graphSmall {x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (s : x+w=1) (ratio : 2*w ≤ x) :
    value p q m n r x w ≤ 5/9 :=
  graphBound p q m n r hx hw s (add_nonneg (add_nonneg (fee_nn m n x w hw ratio _)
    (fee_nn m n x w hw ratio _)) (fee_nn m n x w hw ratio _))
#print axioms graphBound
#print axioms graphSmall
