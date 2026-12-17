import Four
namespace Ordered
set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
-- For a prescribed matching, the prices suffice individually unless all
-- of the other four edges are present. Ranks can be any permutation.
def perm (i j k l : Nat) : Bool :=
  i != j && i != k && i != l && j != k && j != l && k != l
def rate (i j k l : Nat) (a b' d e p q r s : Bool) : Nat :=
    c i j k true a d p + c i j l true b' e q +
    c k l i true a b' r + c k l j true d e s
theorem fixed : ∀ i j k l : Fin 4, perm i j k l →
    ∀ a b' d e p q r s : Bool, (p && q && r && s) = false →
    (a && b' && d && e) = false →
    2 ≤ rate i j k l a b' d e p q r s := by
  decide +kernel
theorem conflict : ∀ ij ik jk h ix jx kx : Bool,
    (h && ix && jx && kx) = false → ij → kx →
    (!ix || !jx || (!h && !(ik && jk)) || (ik && jk)) := by
  decide +kernel
#print axioms fixed
#print axioms conflict
end Ordered
