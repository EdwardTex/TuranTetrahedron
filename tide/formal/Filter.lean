import MatrixSound
import Packet
namespace Tide
noncomputable section

def selectedBit (s : String) (i : Fin 16) (G : Kernel (Fin 5)) : ℕ :=
  ((Fast.select s (Packet.mask G)).testBit i.val).toNat

theorem loss_filters (s : String) (G : Seven) :
    loss G (Fast.filters s (Fast.select s (Packet.mask (extension G 0)) &&&
      Fast.select s (Packet.mask (extension G 1)) &&& Fast.select s (Packet.mask (extension G 2)))) =
      ∑ i : Fin 16, Fast.cell s i.val • (Atom.selector (selectedBit s i)).score G := by
  unfold Fast.filters
  rw [Fast.total_sum, zero_add]
  have distribute (f : Fin 16 → ℤ) : loss G (∑ i, f i) = ∑ i, loss G (f i) := by
    apply Prod.ext <;> simp [loss,Finset.mul_sum,Prod.fst_sum,Prod.snd_sum]
  rw [distribute]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Nat.testBit_and,Atom.score,selectedBit]
  cases h0 : (Fast.select s (Packet.mask (extension G 0))).testBit i.val <;>
    cases h1 : (Fast.select s (Packet.mask (extension G 1))).testBit i.val <;>
    cases h2 : (Fast.select s (Packet.mask (extension G 2))).testBit i.val <;>
    apply Prod.ext <;> simp [loss,nsmul_eq_mul,mul_comm]

theorem filters_sound (s : String) : Score.Sound (fun G =>
    loss G (Fast.filters s (Fast.select s (Packet.mask (extension G 0)) &&&
      Fast.select s (Packet.mask (extension G 1)) &&& Fast.select s (Packet.mask (extension G 2))))) := by
  simp_rw [loss_filters]
  exact Score.Sound.sum (s := fun i G => Fast.cell s i.val • (Atom.selector (selectedBit s i)).score G)
    (fun i => (Atom.selector (selectedBit s i)).sound.scale (Fast.cell s i.val))

#print axioms filters_sound
end
end Tide
