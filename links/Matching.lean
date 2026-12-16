import Mathlib.Combinatorics.Hall.Finite

namespace Flip
open Finset
variable {V I : Type} [DecidableEq V] [Finite I]

/-- H is optimal for a family of forbidden sets of faces. For each potential
addition i list a set N i of old faces. Every forbidden set inside H plus
a batch must meet a listed old face for at least one addition in the batch. -/
theorem matchFaces (bad : Finset V → Prop) (H : Finset V)
    (optimal : ∀ G : Finset V, (∀ Q, bad Q → ¬Q ⊆ G) → #G ≤ #H)
    (new : I → V) (inj : Function.Injective new) (fresh : ∀ i, new i ∉ H)
    (N : I → Finset V) (old : ∀ i, N i ⊆ H)
    (cover : ∀ S : Finset I, ∀ Q, bad Q → Q ⊆ H ∪ S.image new →
      ∃ i ∈ S, ∃ b ∈ N i, b ∈ Q) :
    ∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ N i := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp
  intro S
  let D := S.biUnion N
  have sub : D ⊆ H := by
    intro b hb
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hb
    exact old i hi
  let G := H \ D ∪ S.image new
  have ok : ∀ Q, bad Q → ¬ Q ⊆ G := by
    intro Q hbad hq
    have h : Q ⊆ H ∪ S.image new := by
      intro v hv
      rcases mem_union.mp (hq hv) with g | g
      · exact mem_union_left _ (mem_sdiff.mp g).1
      · exact mem_union_right _ g
    obtain ⟨i,hi,b,hb,hQ⟩ := cover S Q hbad h
    rcases mem_union.mp (hq hQ) with g | g
    · exact (mem_sdiff.mp g).2 (mem_biUnion.mpr ⟨i,hi,hb⟩)
    · obtain ⟨j,_,rfl⟩ := mem_image.mp g
      exact fresh j (old i hb)
  have dis : Disjoint (H \ D) (S.image new) := by
    rw [Finset.disjoint_left]
    intro b hb g
    obtain ⟨j,_,rfl⟩ := mem_image.mp g
    exact fresh j (mem_sdiff.mp hb).1
  have bound := optimal G ok
  unfold G at bound
  rw [card_union_of_disjoint dis, card_image_of_injective S inj,
      card_sdiff sub] at bound
  change #S ≤ #D
  omega

#print axioms matchFaces
end Flip
