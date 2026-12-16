import Lean
open Lean Elab Term

private partial def readNatLE (arr : ByteArray) (start len : Nat) : Nat :=
  if len ≤ 8 then
    Id.run do
      let mut r : Nat := 0
      for j in [0:len] do
        r := (r <<< 8) + (arr[start + (len - 1 - j)]!).toNat
      return r
  else
    let half := len / 2
    let l := readNatLE arr start half
    let h := readNatLE arr (start + half) (len - half)
    l + (h <<< (8*half))
elab "packedLE " f:str : term => do
  let arr ← IO.FS.readBinFile f.getString
  return mkRawNatLit (readNatLE arr 0 arr.size)
