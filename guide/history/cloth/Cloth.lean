import Flow
namespace Cloth
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {m : Mass V} {e : ℝ} {A B C : Row m e}
abbrev Three (V : Type) := V ⊕ V ⊕ V
def line {T : Type} (f g h : V → T) : Three V → T := Sum.elim f (Sum.elim g h)
def arrows (P : Step A B) (Q : Step B C) (R : Step C A) : Three V → Three V → Prop :=
  line (fun i => line (fun _ => False) (P.E i) (fun _ => False))
    (fun i => line (fun _ => False) (fun _ => False) (Q.E i))
    (fun i => line (R.E i) (fun _ => False) (fun _ => False))
def endpt (P : Step A B) (Q : Step B C) (k : V) := ∃ i j, P.E i j ∧ Q.E j k
theorem rigidity (P : Step A B) (Q : Step B C) (R : Step C A)
    (he : 0 ≤ e) (hs : e ≤ 1/110) (hd : 2-e ≤ A.G + B.G + C.G) :
    (∃ X, Shape P Q R X) ∨ (∃ X, Shape Q R P X) ∨ (∃ X, Shape R P Q X) := by
  let w := line m.w m.w m.w
  let U := line (endpt Q R) (endpt R P) (endpt P Q)
  let E := arrows P Q R
  let s := line A.s B.s C.s
  let r := line A.r B.r C.r
  have h : ∃ i, U i := by
    rcases has_chain P Q R hd hs with ⟨i,j,k,h⟩|⟨i,j,k,h⟩|⟨i,j,k,h⟩
    · exact ⟨.inr (.inr k), i,j,h⟩
    · exact ⟨.inl k, i,j,h⟩
    · exact ⟨.inr (.inl k), i,j,h⟩
  have pos : ∀ i, 0 < w i := by
    rintro (i|i|i) <;> exact m.pos i
  have src : ∀ i, s i = ∑ j, if E i j then w j else 0 := by
    rintro (i|i|i) <;>
      simp [s,E,w,arrows,Fintype.sum_sum_type,line,P.src,Q.src,R.src,out,Mass.vol]
  have dst : ∀ j, r j = ∑ i, if E i j then w i else 0 := by
    rintro (i|i|i) <;>
      simp [r,E,w,arrows,Fintype.sum_sum_type,line,P.dst,Q.dst,R.dst,inc,Mass.vol]
  have closed : ∀ i j, U i → E i j → U j := by
    rintro (i|i|i) (j|j|j) ⟨a,b,_,bi⟩ ij <;> first | contradiction | exact ⟨b,i,bi,ij⟩
  obtain ⟨k,hk,low⟩ := escape w pos E U h s r src dst closed
  let t := line A.t B.t C.t
  have rep : ∀ i j, E i j → r j ≤ t i + e := by
    rintro (i|i|i) (j|j|j) ij <;> first | contradiction | exact P.rep i j ij | exact Q.rep i j ij | exact R.rep i j ij
  have tl : 0 ≤ t k := by
    rcases k with i|i|i
    · exact A.tl i
    · exact B.tl i
    · exact C.tl i
  have sk : s k ≤ t k + e := by
    rcases low with hh|⟨j,f,g⟩
    · linarith
    · exact g.trans (rep k j f)
  have hd' : 2-e ≤ B.G+C.G+A.G := by linarith
  have hd'' : 2-e ≤ C.G+A.G+B.G := by linarith
  have big3 : heavy A ∨ heavy B ∨ heavy C := by
    rcases k with i|i|i <;> obtain ⟨a,b,f,g⟩ := hk
    · have := pair Q R P he hd' a b i f g sk
      tauto
    · have := pair R P Q he hd'' a b i f g sk
      tauto
    · have := pair P Q R he hd a b i f g sk
      tauto
  rcases big3 with v|v|v
  · exact .inl (shape P Q R he hs hd v)
  · exact .inr (.inl (shape Q R P he hs hd' v))
  · exact .inr (.inr (shape R P Q he hs hd'' v))
#print axioms rigidity
