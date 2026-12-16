import Data
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
namespace Braid
theorem grams : ∀ i j k : J, dot i j k = ∑ t : J, F i j t * F i k t := by
  native_decide
#print axioms grams
end Braid
