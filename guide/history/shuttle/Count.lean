import Graph
namespace Shuttle.Graph
noncomputable section
open Cloth
open scoped Classical
set_option maxHeartbeats 1200000
variable {V Y Ω : Type} [Fintype V] [Fintype Y] (m : Mass V) (n : Mass Y)
variable (G : Graph Ω) (A B C : V → Ω)
def face :=
  av m fun k => area m (fun i j => G.E (A i) (B j) (C k))
def inside :=
  (face m G A A A + face m G B B B + face m G C C C +
   3*(face m G A A B + face m G B B C + face m G C C A +
      face m G A A C + face m G B B A + face m G C C B) + 6*face m G A B C)/27
def balance :=
  2*absent m G A B C -
  (face m G A A A + face m G B B B + face m G C C C)/3 -
  face m G A A C - face m G B B A - face m G C C B
lemma complement : face m G A B C = 1-absent m G A B C := by
  unfold face absent
  simp only [full,minus,const]
lemma countSide : 9*inside m G A B C =
    5-absent m G B B C-absent m G C C A-absent m G A A B-balance m G A B C := by
  unfold inside balance
  rw [complement m G A A B,complement m G B B C,complement m G C C A,complement m G A B C]
  ring
def linkMass (D : Y → Ω) := av n fun b =>
  area m (fun i j => G.E (A i) (A j) (D b)) +
  area m (fun i j => G.E (B i) (B j) (D b)) +
  area m (fun i j => G.E (C i) (C j) (D b)) +
  2*(area m (fun i j => G.E (A i) (B j) (D b)) +
     area m (fun i j => G.E (A i) (C j) (D b)) +
     area m (fun i j => G.E (B i) (C j) (D b)))
def doubleMass (D F : Y → Ω) :=
  (av n fun b => av n fun d => m.vol (fun i => G.E (A i) (D b) (D d)) +
     m.vol (fun i => G.E (B i) (D b) (D d)) + m.vol (fun i => G.E (C i) (D b) (D d))) +
  2*(av n fun y => av n fun b => m.vol (fun i => G.E (A i) (D b) (F y)) +
     m.vol (fun i => G.E (B i) (D b) (F y)) + m.vol (fun i => G.E (C i) (D b) (F y)))
def total (D F I : Y → Ω) (x w : ℝ) :=
  x^3*inside m G A B C +
  3*x^2*w*((linkMass m n G A B C D + linkMass m n G B C A F + linkMass m n G C A B I)/27) +
  3*x*w^2*((doubleMass m n G A B C D F + doubleMass m n G B C A F I +
    doubleMass m n G C A B I D)/27) + w^3*inside n G D F I

variable {G A B C} {D F I : Y → Ω}
variable (p : Pattern G A B C D) (q : Pattern G B C A F) (r : Pattern G C A B I)
include p in
theorem countOne : linkMass m n G A B C D = 5+forward m n (front p) := by
  have e : ∀ b, area m (fun i j => G.E (A i) (A j) (D b)) = 0 := by
    intro b
    simp only [area,z_no (p.aa b _ _),const]
  unfold forward linkMass
  simp only [e,zero_add]
  rw [←const n 5,←plus]
  apply cong
  intro b
  unfold rate
  simp only [front,row]
  ring
theorem countTwo : doubleMass m n G A B C D F = 5+back m n (sector p q) := by
  unfold doubleMass back rowLoss rowGain
  simp only [minus,const,sector,size]
  ring
theorem countAll (x w : ℝ) :
    total m n G A B C D F I x w =
    density m n (front p) (sector p q) x w (front q) (front r) (sector q r) (sector r p)
      (balance m G A B C) (balance n G D F I) := by
  unfold total density
  rw [countOne m n p,countOne m n q,countOne m n r,countTwo m n p q,countTwo m n q r,
      countTwo m n r p,xMissing,xMissing,xMissing,yMissing,yMissing,yMissing]
  linarith only [congrArg (fun t : ℝ => x^3*t) (countSide m G A B C),
      congrArg (fun t : ℝ => w^3*t) (countSide n G D F I)]
include p q r in
theorem boundTotal {x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (s : x+w=1)
    (a : 0 ≤ balance m G A B C) (b : 0 ≤ balance n G D F I)
    (budget : 0 ≤ fee m n x w (row p)+fee m n x w (row q)+fee m n x w (row r)) :
    total m n G A B C D F I x w ≤ 5/9 := by
  rw [countAll m n p q r]
  exact fiveNinths _ _ _ _ _ _ _ _ _ _ hx hw s budget a b
include p q r in
theorem boundSmall {x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (s : x+w=1)
    (a : 0 ≤ balance m G A B C) (b : 0 ≤ balance n G D F I) (ratio : 2*w ≤ x) :
    total m n G A B C D F I x w ≤ 5/9 :=
  boundTotal m n p q r hx hw s a b (add_nonneg (add_nonneg (fee_nn m n x w hw ratio _)
    (fee_nn m n x w hw ratio _)) (fee_nn m n x w hw ratio _))
#print axioms countAll
#print axioms boundTotal
#print axioms boundSmall
