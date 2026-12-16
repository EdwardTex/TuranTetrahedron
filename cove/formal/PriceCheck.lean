import OrbitFast
import Masks
import Data
import Piece

namespace Tide
open Cover7 OrbitFast ExactPrice

def evaluated (i : Nat) := OrbitFast.orbit table piece (seven i)
def block (b : Nat) := batch evaluated packedLow packedGap 200 b
end Tide
