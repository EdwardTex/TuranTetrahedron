import Std
namespace Mixed
def bit (x : Bool) : Nat := if x then 1 else 0
-- k is the external vertex, x is the vertex in K. The pair ij is marked.
-- u,v record ik and jk. r,s,t,b are xij,xik,xjk,ijk.
def fee (u s : Bool) := bit (u || !s)
theorem mixedFour : ∀ u v r s t b : Bool, !(r && s && t && b) →
    bit r ≤ fee u s + fee v t + bit (!u && !v && !b) := by decide +kernel
-- f = F(x,k), g = F(x,i); E(i,k) = u. Only counted faces have a mark.
theorem ledger : ∀ f g u s : Bool, (s → (f || g || u)) →
    bit f * fee u s + bit s ≤ bit (f || g) + bit (u && s) := by
  decide +kernel
#print axioms mixedFour
#print axioms ledger
end Mixed
