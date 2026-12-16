import Lean
open Lean Elab Term

elab "readScore " f:str : term => do
  let raw ← IO.FS.readFile f.getString
  return mkStrLit raw
namespace Tide
def scoreData : String := readScore "score.dat"
end Tide
