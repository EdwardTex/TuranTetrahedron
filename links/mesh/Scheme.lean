import Std

namespace Mesh
abbrev Row := Array Nat
def points := List.range 5
def bit (i : Nat) : Nat := 1 <<< i
def pop (v : Nat) : Nat := (points.filter v.testBit).length
def sizes := ((List.range 32).map pop).toArray

def pairs := points.flatMap fun i => points.filterMap fun j =>
  if i < j then some (i,j) else none
def triples := pairs.flatMap fun (i,j) => points.filterMap fun k =>
  if j < k then some (i,j,k) else none

def perms : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap fun a =>
    (List.range (a.length+1)).map fun i => a.take i ++ [x] ++ a.drop i

def actions : Array (Row × Row) := ((perms points).map fun p =>
  let u := p.toArray
  let v := ((List.range 32).map fun mask =>
    points.foldl (fun b i => if mask.testBit u[i]! then b ||| bit i else b) 0).toArray
  (u,v)).toArray

def canonical (d : Row) : Bool := Id.run do
  for (p,f) in actions do
    let mut good := true
    for i in [0:5] do
      if sizes[d[i]!]! != sizes[d[p[i]!]!]! then
        good := false
        break
    if good then
      for i in [0:5] do
        let a := f[d[p[i]!]!]!
        if a < d[i]! then return false
        if a > d[i]! then break
  return true

-- All orientations, in non-increasing outdegree. Each earlier row bans its reverse.
def extend (d : Row) (i : Nat) : List Row :=
  let cap := if i == 0 then 4 else sizes[d[i-1]!]!
  let ban := (List.range i).foldl (fun b j =>
    if d[j]!.testBit i then b ||| bit j else b) (bit i)
  (List.range 32).filterMap fun s =>
    if s > 0 && s &&& ban == 0 && sizes[s]! ≤ cap then some (d.push s) else none
def bases := (points.foldl (fun l i => l.flatMap fun a => extend a i) [#[]]).filter canonical

structure Edge where
  i : Nat
  j : Nat
  n : Nat
  u : Bool
  deriving Repr, BEq, Inhabited

abbrev Test := Array Int × Bool

def compareMass (x y : Nat) (c : Nat := 1) (strict : Bool := false) : Test :=
  ((points.map fun i => Int.ofNat (x.testBit i).toNat - c * Int.ofNat (y.testBit i).toNat).toArray, strict)

-- Project one coordinate with integer arithmetic. Every coordinate is positive.
def possible (l : List Test) : Bool := Id.run do
  let mut pool := l
  for k in [0:5] do
    let mut keep := []
    let mut pos := [compareMass (bit k) 0 1 true]
    let mut neg := []
    for (a,s) in pool do
      if a.all (· ≤ 0) && (s || a.any (· < 0)) then return false
      if a.any (· < 0) then
        if a[k]! > 0 then pos := (a,s)::pos
        else if a[k]! < 0 then neg := (a,s)::neg
        else keep := (a,s)::keep
    for (a,s) in pos do
      for (b,t) in neg do
        let v := (points.map fun r => a[k]!*b[r]! - b[k]!*a[r]!).toArray
        if v.all (· ≤ 0) && (s || t || v.any (· < 0)) then return false
        if v.any (· < 0) && !keep.contains (v,s||t) then keep := (v,s||t)::keep
    pool := keep
  return true

def blanks (d : Row) := pairs.filter fun (i,j) => !d[i]!.testBit j && !d[j]!.testBit i

def viable (d : Row) (es : List Edge) : Bool := Id.run do
  let mut l := []
  for i in points do
    let q := es.foldl (fun a e => if e.i == i && e.u then a ||| bit e.j else a) d[i]!
    l := compareMass d[i]! (bit i) :: compareMass 31 q 2 :: l
  for (i,j) in blanks d do
    if !es.any (fun e => (e.i == i && e.j == j) || (e.j == i && e.i == j)) then
      l := compareMass d[i]! (bit i + bit j) :: compareMass d[j]! (bit i + bit j) :: l
  for e in es do
    l := compareMass d[e.i]! (bit e.j) e.n (e.n == 1) :: l
    if e.n == pop d[e.i]! then
      for k in points do
        if d[e.i]!.testBit k then l := compareMass (bit k) (bit e.j) :: l
  return possible l

def opens (d : Row) (i j : Nat) : Bool :=
  points.any fun x =>
    let q := 31 - bit x
    q.testBit i && q.testBit j && q &&& d[i]! != 0 &&
      points.all (fun a => a == x || pop (q &&& d[a]!) ≤ 1)

def options (d : Row) (i j : Nat) : List Edge :=
  if !opens d i j then [] else
  (List.range (pop d[i]!)).flatMap fun r =>
    let e : Edge := ⟨i,j,r+1,true⟩
    if r == 0 then [e] else [e,{e with u := false}]

def schemes (d : Row) : List (List Edge) :=
  let l := (blanks d).foldl (fun L (i,j) =>
    let opts := options d i j ++ options d j i
    L.flatMap fun es => es :: (opts.map (· :: es))) [[]]
  l.filter (fun es => !es.isEmpty && viable d es)

def allSchemes := bases.flatMap fun d => (schemes d).map (d,·)
end Mesh
