import Extremal
import PieceEq
import OrbitMatch
import Complete
namespace Tide

theorem fullyIdentified : ∀ i : Fin 1295600, concreteRow (model i) = twicePriceTable i :=
  matchedOfOrbit piece_eq allBlocks

theorem fullyPriced : Priced concreteRow := pricedOfOrbit piece_eq allBlocks

theorem boundFromSampling (H : ∀ n : ℕ, Kernel (Fin n)) (h : ∀ n, Free (H n))
    (π : ℝ) (lim : Filter.Tendsto (fun n => density (H n)) Filter.atTop (nhds π)) : π ≤ U :=
  concreteBound fullyPriced H h π lim
#print axioms fullyIdentified
#print axioms fullyPriced
#print axioms boundFromSampling
end Tide

namespace Tide
theorem tetrahedronDensity_le : tetrahedronDensity ≤ U :=
  upper_of_certificate fullyPriced concreteDecomposes

theorem tetrahedronDensity_lt : tetrahedronDensity < 557260764050/10^12 :=
  lt_of_le_of_lt tetrahedronDensity_le compare.2.1

#print axioms tetrahedronDensity_le
#print axioms tetrahedronDensity_lt
end Tide

namespace Tide
/-- The unconditional result with the exact rational displayed. -/
theorem verifiedUpperBound :
    tetrahedronDensity ≤ 1074985655044200422 / 1929053190885091829 :=
  tetrahedronDensity_le
#print axioms verifiedUpperBound
end Tide
