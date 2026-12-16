import Std

namespace SixStep
abbrev Row := Array Nat
def points := List.range 6
def bit (i : Nat) : Nat := 1 <<< i
def pop (v : Nat) : Nat := (points.filter v.testBit).length
def sizes := ((List.range 64).map pop).toArray

def pairs := points.flatMap fun i => points.filterMap fun j =>
  if i < j then some (i,j) else none
def triples := pairs.flatMap fun (i,j) => points.filterMap fun k =>
  if j < k then some (i,j,k) else none
def three := triples.toArray
def masks := (triples.map fun (i,j,k) => bit i + bit j + bit k).toArray
def tetra := ((List.range 64).filter (fun t => pop t == 4)).map fun t =>
  (List.range 20).foldl (fun b r =>
    if masks[r]! &&& t == masks[r]! then b ||| bit r else b) 0

def perms : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap fun a =>
    (List.range (a.length+1)).map fun i => a.take i ++ [x] ++ a.drop i

def actions : Array (Row × Row) := ((perms points).map fun p =>
  let u := p.toArray
  let v := ((List.range 64).map fun mask =>
    points.foldl (fun b i => if mask.testBit u[i]! then b ||| bit i else b) 0).toArray
  (u,v)).toArray

def canonical (d : Row) : Bool := Id.run do
  for (p,f) in actions do
    let mut good := true
    for i in [0:6] do
      if sizes[d[i]!]! != sizes[d[p[i]!]!]! then
        good := false
        break
    if good then
      for i in [0:6] do
        let a := f[d[p[i]!]!]!
        if a < d[i]! then return false
        if a > d[i]! then break
  return true

-- All orientations, in non-increasing outdegree. Each earlier row bans its reverse.
def extend (d : Row) (i : Nat) : List Row :=
  let cap := if i == 0 then 5 else sizes[d[i-1]!]!
  let ban := (List.range i).foldl (fun b j =>
    if d[j]!.testBit i then b ||| bit j else b) (bit i)
  (List.range 64).filterMap fun s =>
    if s > 0 && s &&& ban == 0 && sizes[s]! ≤ cap then some (d.push s) else none
def bases := (points.foldl (fun l i => l.flatMap fun a => extend a i) [#[]]).filter canonical

def allowed (d : Row) : Nat := Id.run do
  let mut h := 0
  for r in [0:20] do
    let (i,j,k) := three[r]!
    let s := masks[r]!
    if sizes[d[i]! &&& s]! < 2 && sizes[d[j]! &&& s]! < 2 && sizes[d[k]! &&& s]! < 2 then
      h := h ||| bit r
  return h

def split : Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, _ => []
  | fuel+1, a, h, lock => Id.run do
    for t in tetra do
      if h &&& t == t then
        let mut l := lock
        let mut out := []
        for j in [0:20] do
          if t.testBit j && !l.testBit j then
            out := split fuel a (h ^^^ bit j) l ++ out
            l := l ||| bit j
        return out
    for j in [0:20] do
      if a.testBit j && !h.testBit j then
        let b := h ||| bit j
        if !(tetra.any fun t => b &&& t == t) then return []
    return [h]

def links (d : Row) (h : Nat) : Row := Id.run do
  let mut l := Array.replicate 36 0
  for i in [0:6] do
    l := l.set! (7*i) d[i]!
    for j in [0:6] do
      if d[i]!.testBit j then
        l := (l.set! (6*i+j) (bit i)).set! (6*j+i) (bit i)
  for r in [0:20] do
    if h.testBit r then
      let (i,j,k) := three[r]!
      for (a,b,c) in [(i,j,k),(j,i,k),(k,j,i),(j,k,i),(i,k,j),(k,i,j)] do
        let s := 6*a+b
        l := l.set! s (l[s]! ||| bit c)
  return l

def saturated (d l : Row) : Bool := pairs.all fun (i,j) =>
  d[i]!.testBit j || d[j]!.testBit i ||
  ((d[i]! &&& l[6*i+j]! != 0) && (d[j]! &&& l[6*i+j]! != 0))

def candidates := bases.flatMap fun d =>
  let a := allowed d
  (split 21 a a 0).filterMap fun h =>
    let l := links d h
    if saturated d l then some l else none
end SixStep
