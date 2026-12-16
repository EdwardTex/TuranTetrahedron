import GramSound
import Filter

/-! Concrete Tide score. Six Gram families and one curvature family are
assembled from actual integer factor rows. The two signed DS4 pieces
use the same rooted flag with opposite choices of the reference triple.
Each permutation is counted, so the two integer slacks are doubled. -/
namespace Tide
noncomputable section
open Fast Packet

def orderedScore (s : String) : Score := fun G =>
  proofBlock0 s G + proofBlock1 s G + proofBlock2 s G +
  proofBlock3 s G + proofBlock4 s G + proofBlock5 s G + proofBlock6 s G +
  loss G (filters s (select s (mask (extension G 0)) &&& select s (mask (extension G 1)) &&&
    select s (mask (extension G 2)))) +
  (40000000000000000 : ℕ) • Atom.edge.score G +
  (Atom.independent (fun g => -alpha s (mask g))).score G +
  (Atom.linear (fun g => -alpha s (mask (sample g ![4,0,1,2])))).score G +
  (Atom.linear (fun g => beta s (mask (sample g ![4,0,1,2,3])))).score G

theorem orderedSound (s : String) : (orderedScore s).Sound := by
  have g := ((proofBlock0_sound s).add (proofBlock1_sound s)).add (proofBlock2_sound s)
  have gg := ((g.add (proofBlock3_sound s)).add (proofBlock4_sound s)).add (proofBlock5_sound s)
  have gf := (gg.add (proofBlock6_sound s)).add (filters_sound s)
  have ge := gf.add (Atom.edge.sound.scale 40000000000000000)
  have ga := ge.add (Atom.independent (fun g => -alpha s (mask g))).sound
  have gb := ga.add (Atom.linear (fun g => -alpha s (mask (sample g ![4,0,1,2])))).sound
  exact gb.add (Atom.linear (fun g => beta s (mask (sample g ![4,0,1,2,3])))).sound

def baseScore := orderedScore scoreData
def concreteRow := (symScore baseScore).row

theorem concreteDecomposes : Decomposes concreteRow :=
  (symScore_sound (orderedSound scoreData)).decomposes

theorem concreteInvariant (G : Seven) (p : Equiv.Perm (Fin 7)) :
    concreteRow (sample G p) = concreteRow G :=
  symScore_row_invariant _ G p

theorem concreteBound (p : Priced concreteRow) (H : ∀ n : ℕ, Kernel (Fin n))
    (h : ∀ n, Free (H n)) (π : ℝ)
    (lim : Filter.Tendsto (fun n => density (H n)) Filter.atTop (nhds π)) : π ≤ U :=
  tetrahedron_of_rows p concreteDecomposes H h π lim

#print axioms concreteDecomposes
#print axioms concreteInvariant
#print axioms concreteBound
end
end Tide
