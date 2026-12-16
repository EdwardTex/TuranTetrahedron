import Search
namespace SixStep

-- Row x records the sets no heavier than x.
abbrev Rel := Array UInt64
def flag (s : Nat) : UInt64 := 1 <<< s.toUInt64
def implies (r : Rel) (s t : Nat) := r[s]! &&& flag t != 0

def shifts := ((List.range 64).map fun mask =>
  (List.range 64).filter (fun i => mask &&& i == 0)).toArray

def add (r : Rel) (s t : Nat) : Rel := Id.run do
  let mask := s ^^^ t
  let a := mask &&& s
  let b := mask &&& t
  let mut u := r
  for e in shifts[mask]! do
    let i := a ||| e
    u := u.set! i (u[i]! ||| flag (b ||| e))
  return u

def init : Rel := points.foldl (fun r i => add r (bit i) 0)
  (((List.range 64).map flag).toArray)

def sets := ((List.range 64).map fun s => points.filter s.testBit).toArray

def seed (l : Row) : Rel := Id.run do
  let mut r := init
  for i in [0:6] do
    for j in [i:6] do
      let a := l[6*i+j]!
      for s in [1:64] do
        if !implies r a s then
          let mut ok := true
          for k in sets[s]! do
            if l[6*i+k]! &&& l[6*j+k]! &&& s != 0 then
              ok := false
              break
          if ok then r := add r a s
  return r

def close (r : Rel) : Rel := Id.run do
  let mut u := r
  for k in [0:64] do
    let c := flag k
    let row := u[k]!
    for i in [0:64] do
      if u[i]! &&& c != 0 then u := u.set! i (u[i]! ||| row)
  return u

def more (r : Rel) : Rel := Id.run do
  let mut u := r
  for i in [0:64] do
    for j in [0:64] do
      if implies r i j && i != j then u := add u i j
  return u

def clash (l : Row) (r : Rel) : Bool :=
  r[0]! != 1 || pairs.any fun (i,j) =>
    let a := l[6*i+j]!
    implies r l[7*i]! a && implies r l[7*j]! a

def failsRegular (l : Row) (r : Rel) : Bool :=
  (points.all fun i => points.all fun j => implies r (bit i) (bit j)) &&
  (let deg := fun i => (points.map fun j => sizes[l[6*i+j]!]!).sum
   points.any fun i => deg i != deg 0)

-- A zero-sum sign vector with zero quadratic form for every weight.
def flat (l : Row) : Bool :=
  (List.range 64).any fun v => sizes[v]! == 3 &&
    points.all fun k =>
      let ordered := (points.map fun i => sizes[l[6*k+i]!]!).sum
      let across := (points.map fun i =>
        if v.testBit i then 0 else sizes[l[6*k+i]! &&& v]!).sum
      ordered == 4 * across

def result (l : Row) : Nat := Id.run do
  let mut r := seed l
  for _ in [0:6] do
    r := close r
    if clash l r then return 1
    if failsRegular l r then return 2
    r := more r
  return if flat l then 3 else 0

def summary : Row := candidates.foldl (fun a l =>
  let k := result l
  a.set! k (a[k]! + 1)) #[0,0,0,0]
end SixStep
