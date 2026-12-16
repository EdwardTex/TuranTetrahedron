import CutCore

namespace Tide.Fast
open Slice
def digit (s : String) (i : Nat) := (s.get ⟨i⟩).toNat - 33
def cell (s : String) (i : Nat) :=
  let j := 10*i
  digit s j + 90*(digit s (j+1) + 90*(digit s (j+2) + 90*(digit s (j+3) +
  90*(digit s (j+4) + 90*(digit s (j+5) + 90*(digit s (j+6) + 90*(digit s (j+7) +
  90*(digit s (j+8) + 90*digit s (j+9)))))))))
def signed (s : String) (i : Nat) : Int := (cell s i : Int) - 2^63

@[specialize] def total (f : Nat → Int) : Nat → Int → Int
  | 0, a => a
  | n+1, a => total f n (a + f n)

structure Features where
  rank : Nat
  dim : Nat
  col : Nat → Nat
  values : Vector (Vector Int rank) dim

/-- Returns zero when the column is out of range. -/
def feature (g : Features) (i j : Nat) : Int :=
  if a : i < g.dim then
    if b : j < g.rank then g.values[i][j] else 0
  else 0

def dot (g : Features) (i j : Nat) : Int :=
  total (fun k => feature g i k * feature g j k) g.rank 0

def rootInfo (s : String) (b ext root : Nat) : Features :=
  let i := 2578636 + 4*(1024*b+root)
  let rank := cell s i
  let dim := cell s (i+1)
  let lookup := cell s (i+2)
  let start := cell s (i+3)
  let cols := Vector.ofFn (n:=ext) fun j => cell s (lookup+j.val)
  ⟨rank,dim,fun x => cols.toArray[x]?.getD 0,
    Vector.ofFn fun j => Vector.ofFn fun k => signed s (start + k.val*dim + j.val)⟩

structure Box (α : Type) where
  get : α
  tag : Nat

@[noinline] def prepareRoot (g : Features) : Box (Nat → Nat → Int) :=
  let dots := Vector.ofFn (n:=g.dim) fun i =>
    Vector.ofFn (n:=g.dim) fun j => dot g i.val j.val
  ⟨fun x y =>
    let i := g.col x
    let j := g.col y
    if a : i < g.dim then
      if b : j < g.dim then dots[i][j] else 0
    else 0, 0⟩

structure Config where
  radix : Nat
  groups : Vector Features radix

def config (s : String) (b r ext : Nat) : Config :=
  ⟨r,Vector.ofFn fun i => rootInfo s b ext i.val⟩

@[noinline] def matrix (c : Config) : Box (Nat → Nat → Int) :=
  let a := Vector.ofFn (n:=c.radix) fun i => prepareRoot c.groups[i.val]
  ⟨fun x y =>
    let g := x % c.radix
    if h : g < c.radix then
      if g = y % c.radix then a[g].get (x/c.radix) (y/c.radix) else 0
    else 0, 0⟩

def cfg0 (s : String) := config s 0 1 2
def cfg1 (s : String) := config s 1 1 16
def cfg2 (s : String) := config s 2 16 64
def cfg3 (s : String) := config s 3 1 16
def cfg4 (s : String) := config s 4 2 512
def cfg5 (s : String) := config s 5 1024 1024
def cfg6 (s : String) := config s 6 16 64

def filters (s : String) (m : Nat) : Int :=
  total (fun i => if m.testBit i then cell s i else 0) 16 0

def alpha (s : String) (m : Nat) := signed s (16+m)
def beta (s : String) (m : Nat) := signed s (32+m)
def select (s : String) (m : Nat) := cell s (1056+m) % 65536

@[noinline] def tabulate {α : Type} (n : Nat) (f : Nat → α) : Box (Nat → α) :=
  let t := Vector.ofFn (n:=n) (fun j => f j.val)
  ⟨fun i => if h : i < n then t[i] else f i, 0⟩

def proj {n : Nat} (a : Vector (Fin 7) n) := prepare fun i : Fin n => a[i.val]
def xyz := proj #v[4,5,6]
def p0 := proj #v[1,2,3]
def p1 := proj #v[1,2,3,4]
def p2 := proj #v[1,2,5,6]
def p3 := proj #v[1,2,3,4,5]
def p4 := proj #v[1,2,3,4,6]
def p5 := proj #v[0,1,2,3]
def p6 := proj #v[0,4,5,6]
def p7 := proj #v[0,1,2,3,4]
def p8 := proj #v[0,1,2,5,6]
def p9 := proj #v[0,1,2,3,4,5]
def p10 := proj #v[0,1,2,3,4,6]
def p11 := proj #v[0,1,2,3,5]
def p12 := proj #v[0,1,2,3,6]
def p13 := proj #v[4,0,1,2]
def p14 := proj #v[4,0,1,2,3]

@[noinline] def make (s : String) : Box (Nat → Int × Int) :=
  let a := (tabulate 16 (alpha s)).get
  let b := (tabulate 1024 (beta s)).get
  let hits := (tabulate 1024 (select s)).get
  let flt := (tabulate 65536 (filters s)).get
  let g0 := (matrix (cfg0 s)).get
  let g1 := (matrix (cfg1 s)).get
  let g2 := (matrix (cfg2 s)).get
  let g3 := (matrix (cfg3 s)).get
  let g4 := (matrix (cfg4 s)).get
  let g5 := (matrix (cfg5 s)).get
  let g6 := (matrix (cfg6 s)).get
  ⟨fun m =>
    let e := read xyz m
    let t := read p5 m
    let x := read p7 m
    let y := read p11 m
    let z := read p12 m
    let gain : Int := 40000000000000000 + a t - a (read p13 m) + b (read p14 m)
    let loss := g6 x y + flt (hits x &&& hits y &&& hits z)
    let gram := g0 (read p0 m) e + g1 (read p1 m) (read p2 m) +
        g2 (read p3 m) (read p4 m) + g3 t (read p6 m) + g4 x (read p8 m) +
        g5 (read p9 m) (read p10 m)
    let net := gain - loss
    (gram + e * net, -net), 0⟩
end Tide.Fast
