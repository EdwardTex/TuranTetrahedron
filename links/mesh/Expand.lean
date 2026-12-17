import Scheme
namespace Mesh
abbrev Pt := Nat × Row
abbrev Group := Array Pt
abbrev Face := Nat × Nat × Nat

-- Give every point the full Cartesian product of its outgoing labels.
def classes (es : List Edge) : Group :=
  (points.flatMap fun i =>
    let start := [Array.replicate 5 0]
    let ls := es.foldl (fun L e =>
      if e.i != i then L else L.flatMap fun z =>
        (List.range (e.n + e.u.toNat)).map fun r => z.set! e.j r) start
    ls.map (i,·)).toArray

def insertFace (n : Nat) (l : Row) (f : Face) : Row := Id.run do
  let (x,y,z) := f
  let mut r := l
  for (a,b,c) in [(x,y,z),(y,z,x),(z,x,y)] do
    r := r.set! (a*n+b) (r[a*n+b]! ||| bit c)
    r := r.set! (b*n+a) (r[b*n+a]! ||| bit c)
  return r

def reps (d : Row) (es : List Edge) (g : Group) : Row := Id.run do
  let n := g.size
  let mut l := Array.replicate (n*n) 0
  for x in [0:n] do
    let (i,u) := g[x]!
    for y in [x:n] do
      let (b,v) := g[y]!
      if b != i then continue
      for z in [0:n] do
        let j := g[z]!.1
        if d[i]!.testBit j || es.any (fun e => e.i == i && e.j == j &&
            (u[j]! != v[j]! || u[j]! ≥ e.n)) then
          l := insertFace n l (x,y,z)
  return l

def atLetter (g : Group) (i : Nat) := (List.range g.size).filter fun x => g[x]!.1 == i

def indexAt (g : Group) (f : Face) (bs : List Edge) : Nat :=
  bs.foldl (fun r e =>
    let (x,y,z) := f
    let a := if g[x]!.1 == e.i then x else if g[y]!.1 == e.i then y else z
    r * (e.n + e.u.toNat) + g[a]!.2[e.j]!) 0

-- A bit may depend on one head, and on at most one label if both have U.
def readers (es : List Edge) (h : List Nat) : List (List Edge) :=
  [[]] ++ (h.flatMap fun j =>
    let b := es.filter fun e => e.j == j && h.contains e.i
    if b.all (fun e => e.u) then b.map (fun e => [e]) else [b])

def patterns (d : Row) (es : List Edge) (g : Group) (l : Row) (t : Face) : List (List Face) := Id.run do
  let (i,j,k) := t
  let h := [i,j,k]
  if h.any (fun a => pop (d[a]! &&& (bit i + bit j + bit k)) ≥ 2) then return [[]]
  let f := (atLetter g i).flatMap fun x => (atLetter g j).flatMap fun y =>
    (atLetter g k).map fun z => (x,y,z)
  let mut pp := []
  for bs in readers es h do
    let width := bs.foldl (fun a e => a*(e.n + e.u.toNat)) 1
    for mask in [0:bit width] do
      let p := f.filter fun a => mask.testBit (indexAt g a bs)
      if pp.contains p then continue
      let mut good := true
      for e in es do
        if h.contains e.i && h.contains e.j then
          for a in h do
            if a != e.j && d[e.i]!.testBit a then
              let used := p.map (fun z => indexAt g z [e])
              let dest := points.filter d[e.i]!.testBit
              if e.n == dest.length && used.isEmpty then good := false
              if used.any (fun b => b ≥ e.n || used.any (· != b) ||
                  (dest.length == e.n && dest.idxOf a != b)) then good := false
      if !good then continue
      -- No tetrahedron on one repeated letter and the other two letters.
      let n := g.size
      let r := p.foldl (insertFace n) l
      if p.any (fun (x,y,z) => (r[x*n+y]! &&& r[x*n+z]! &&& r[y*n+z]!) != 0) then continue
      pp := p :: pp
  return pp

def fuse (l : Row) (delta : List (Nat × Nat)) : Row :=
  delta.foldl (fun a (k,s) => a.set! k (a[k]! ||| s)) l

def encode (n : Nat) (p : List Face) : List (Nat × Nat) :=
  let v := p.foldl (insertFace n) (Array.replicate (n*n) 0)
  (List.range (n*n)).filterMap fun i => if v[i]! == 0 then none else some (i,v[i]!)

-- 0 passes both checks, 1 tetrahedron, 2 strictly extendible link row.
def screen (n : Nat) (l : Row) : Nat := Id.run do
  for i in [0:n] do
    for j in [i:n] do
      let a := l[i*n+j]!
      for k in [0:n] do
        let b := l[i*n+k]! &&& l[j*n+k]!
        if a.testBit k then
          if b &&& a != 0 then return 1
        else if b &&& (a ||| bit k) == 0 then return 2
  return 0

abbrev Summary := Row × List (Nat × Row)
def traverseTables (n : Nat) (l : Row) (acc : Summary) :
    List (List (List (Nat × Nat))) → Summary
  | [] =>
    let r := screen n l
    (acc.1.set! r (acc.1[r]! + 1), if r == 0 then (n,l) :: acc.2 else acc.2)
  | p::q => p.foldl (fun s y => traverseTables n (fuse l y) s q) acc

def scan (acc : Summary) (s : Row × List Edge) : Summary :=
  let (d,es) := s
  let g := classes es
  let l := reps d es g
  let opts := triples.map fun t => (patterns d es g l t).map (encode g.size)
  traverseTables g.size l acc opts

def totals := allSchemes.foldl scan (#[0,0,0],[])
end Mesh
