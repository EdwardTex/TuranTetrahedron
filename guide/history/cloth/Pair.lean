import Base
namespace Cloth
open scoped Classical
variable {V : Type} [Fintype V] {m : Mass V} {e : ℝ}
structure Row (m : Mass V) (e : ℝ) where
  r : V → ℝ
  s : V → ℝ
  t : V → ℝ
  G : ℝ
  rl : ∀ a, 0 ≤ r a
  tl : ∀ a, 0 ≤ t a
  su : ∀ a, s a ≤ 1
  deg : ∀ a, G ≤ r a + s a - t a
  hall : G ≤ 1 + e
  miss : ∀ x, m.vol (fun i => 1+e < s x + s i) ≤ t x
structure Step (A B : Row m e) where
  E : V → V → Prop
  src : ∀ i, A.s i = out m E i
  dst : ∀ i, B.r i = inc m E i
  rep : ∀ i j, E i j → B.r j ≤ A.t i + e
  rgb : ∀ i j, E i j → A.r i + B.s j ≤ 1 + e
def heavy (A : Row m e) := 1 - 40*e ≤ m.vol (fun i => 1 - 10*e ≤ A.s i)
variable {A B C : Row m e}
theorem pair (P : Step A B) (Q : Step B C) (R : Step C A)
    (he : 0 ≤ e) (hd : 2-e ≤ A.G + B.G + C.G)
    (x y z : V) (xy : P.E x y) (yz : Q.E y z) (hz : C.s z ≤ C.t z + e) :
    heavy A ∨ heavy B := by
  have high : ∀ i, P.E i y → 1-5*e ≤ A.s i := by
    intro i f
    linarith only [hd, A.deg i,B.deg y,C.deg z,P.rep i y f,P.rgb i y f,Q.rep y z yz,hz]
  have tx : A.t x ≤ B.r y + 4*e := by
    linarith only [hd, A.deg x,B.deg y,C.deg z,P.rgb x y xy,Q.rep y z yz,hz,A.su x]
  by_cases h : 1-20*e ≤ B.r y
  · left
    unfold heavy
    rw [P.dst] at h
    exact le_trans (by linarith : 1-40*e ≤ inc m P.E y) (m.inc _ _ fun i f => by linarith [high i f])
  obtain ⟨a,ha⟩ : ∃ a, ¬ 1+e < A.s x + A.s a := by
    apply m.any
    rw [m.comp]
    linarith [A.miss x]
  have sa : A.s a ≤ 6*e := by linarith [high x xy]
  have sub : 1 < B.s y + A.r a := by
    linarith only [hd,A.deg a,A.tl a,B.deg y,C.deg z,Q.rep y z yz,hz,h,sa,he]
  rw [Q.src, R.dst] at sub
  obtain ⟨u,yu,ua⟩ := m.meet _ _ sub
  have high' : ∀ i, Q.E i u → 1-10*e ≤ B.s i := by
    intro i f
    linarith only [hd, B.deg i,C.deg u,A.deg a,Q.rep i u f,Q.rgb i u f,R.rep u a ua,sa,A.tl a]
  have ty : B.t y ≤ C.r u + 9*e := by
    linarith only [hd,B.deg y,C.deg u,A.deg a,Q.rgb y u yu,R.rep u a ua,sa,A.tl a,B.su y]
  right
  unfold heavy
  suffices p : 1-40*e ≤ C.r u by
    rw [Q.dst] at p
    exact le_trans p (m.inc _ _ high')
  by_contra! no
  obtain ⟨b,xb,hb⟩ : ∃ b, P.E x b ∧ ¬ 1+e < B.s y + B.s b := by
    apply m.meet
    rw [m.comp, ← show A.s x = m.vol (P.E x) from P.src x]
    linarith only [B.miss y,high x xy,ty,no,he]
  have sb : B.s b ≤ 11*e := by linarith [high' y yu]
  linarith only [hd,B.deg b,B.tl b,C.deg u,A.deg a,Q.rgb y u yu,R.rep u a ua,sa,A.tl a,
    P.rep x b xb,tx,no,he,sb]
