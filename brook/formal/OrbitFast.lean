import Lean

namespace OrbitFast
abbrev Coeff := Int × Int
abbrev Lookup := Vector (Vector Nat 35) 5040

def relabelAux (row : Vector Nat 35) (m : Nat) : Nat → Nat → Nat
  | 0,v => v
  | i+1,v =>
    let u := if h : i < 35 then row[i] else 0
    relabelAux row m i (2*v + (m.testBit u).toNat)

def relabel (row : Vector Nat 35) (m : Nat) : Nat := relabelAux row m 35 0

def addTerms (f : Nat → Coeff) : Nat → Coeff → Coeff
  | 0,v => v
  | i+1,v =>
    let w := f i
    addTerms f i (w.1+v.1,w.2+v.2)

def orbit (table : Lookup) (piece : Nat → Coeff) (m : Nat) : Coeff :=
  addTerms (fun i => if h : i < 5040 then piece (relabel table[i] m) else (0,0)) 5040 (0,0)

def costOK (w : Coeff) (x y : Nat) : Bool :=
  let l : Int := x + 1
  let h : Int := l + ((y : Int) + 1)
  (-(1000000000 * w.1 + 557260814 * w.2) == 2*l) &&
  (-(1000000000 * w.1 + 1000000000 * w.2) == 2*h)

def digit (x i : Nat) := (x >>> (256*i)) % (2^256)

def sweep (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | i+1 => f i && sweep f i

def check (f : Nat → Coeff) (x y offset : Nat) : Nat → Bool :=
  sweep (fun i => costOK (f (offset+i)) (digit x i) (digit y i))

def batch (f : Nat → Coeff) (x y blockSize : Nat) (b : Nat) : Bool :=
  let n := b*blockSize
  let mask := (1 <<< (256*blockSize)) - 1
  check f ((x >>> (256*n)) &&& mask) ((y >>> (256*n)) &&& mask) n blockSize

end OrbitFast
