import Extremal
import Coverage
import Concrete
import Prices

/-! The only computation needed at this interface is equality between two
explicit functions on the finite catalogue. No free row function, probability
measure, real parameter, or expectation occurs in this equality. -/
noncomputable section
namespace Tide

def Matches : Prop := ∀ i : Fin 1295600, concreteRow (model i) = twicePriceTable i

theorem priced_of_matches (eq : Matches) : Priced concreteRow := by
  intro G h
  obtain ⟨i, p, e⟩ := catalogueCoverage G h
  rw [← concreteInvariant G p, e, eq i]
  exact twiceTableAccepted i

theorem tetrahedron_of_matches (eq : Matches) (H : ∀ n : ℕ, Kernel (Fin n))
    (h : ∀ n, Free (H n)) (π : ℝ)
    (lim : Filter.Tendsto (fun n => density (H n)) Filter.atTop (nhds π)) : π ≤ U :=
  concreteBound (priced_of_matches eq) H h π lim

theorem density_of_matches (eq : Matches) : tetrahedronDensity ≤ U :=
  upper_of_certificate (priced_of_matches eq) concreteDecomposes
#print axioms density_of_matches

#print axioms concreteDecomposes
#print axioms catalogueCoverage
#print axioms twiceTableAccepted
#print axioms priced_of_matches
#print axioms tetrahedron_of_matches
end Tide
