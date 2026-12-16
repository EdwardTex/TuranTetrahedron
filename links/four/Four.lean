import Std

namespace Four
set_option maxRecDepth 8000
set_option maxHeartbeats 9000000
abbrev Pt := List Nat
def A : Pt := [1,0,0,0]
def B : Pt := [1,1,0,0]
def C : Pt := [1,1,1,0]
def D : Pt := [1,1,1,1]
def E : Pt := [2,2,1,1]
def L : Pt := [2,1,1,0]
def M : Pt := [2,1,1,1]
def N : Pt := [3,2,1,1]
def U : Pt := [3,1,1,1]
def V : Pt := [4,2,1,1]
def cells : List (List Pt) :=
  [[L,B,C,E],[N,B,L,E],[V,B,L,N],[A,B,L,V],[M,C,D,E],
   [L,C,M,E],[N,L,M,E],[U,L,M,N],[V,L,U,N],[A,L,U,V]]

abbrev Test := Pt × Pt × Pt
def tests : List Test := (cells.flatMap fun t => t.flatMap fun x =>
  t.flatMap fun y => t.map fun z =>
    let p := [x,y,z].mergeSort
    (p[0]!,p[1]!,p[2]!)).eraseDups

abbrev Word := Nat × Nat × Nat
def six (t : Test) (r : Word) :=
  let (x,y,z) := t
  let (i,j,k) := r
  x[i]! * y[j]! * z[k]! + x[i]! * z[j]! * y[k]! +
  y[i]! * x[j]! * z[k]! + y[i]! * z[j]! * x[k]! +
  z[i]! * x[j]! * y[k]! + z[i]! * y[j]! * x[k]!

def upper (t : Test) : Nat :=
  let (x,y,z) := t
  let a := 10*x.sum*y.sum*z.sum
  -- Require strictness off C for a repeated ray. E is checked separately.
  if x == y && y == z && z != C then (a-1)/3 else a/3

def hit (m a b c : Nat) :=
  m.testBit (4*a+2*b+c)
def pairOK (m : Nat) : Bool :=
  let d := [0,1]
  !hit m 0 0 0 && !hit m 1 1 1 &&
  d.all fun i => d.all fun j => d.all fun k => d.all fun l =>
    !(hit m i j k && hit m i j l && hit m i k l && hit m j k l)
def codes := ((List.range 256).filter pairOK).toArray

def allWords (n : Nat) :=
  let c := List.range n
  c.flatMap fun i => c.flatMap fun j => c.flatMap fun k => c.map fun l =>
    [(i,j,k), (i,j,l), (i,k,l), (j,k,l)]
def rb (u : Word) :=
  u.1 != u.2.1 && u.1 != u.2.2 && u.2.1 != u.2.2
def labels := [0,1,2,3]
def rain (i j k : Nat) : List Word :=
  [(i,j,k),(i,k,j),(j,i,k),(j,k,i),(k,i,j),(k,j,i)]
def colors := rain 0 1 2 ++ rain 0 1 3 ++ rain 0 2 3 ++ rain 1 2 3
def rainMask (r : List Word) :=
  r.foldl (fun z t => z ||| 2^(colors.idxOf t)) 0
def four := ((allWords 4).filter fun t => t.all rb).map rainMask
def pairWord (t : Word) :=
  let (i,j,k) := t
  let l := min i (min j k)
  let h := max i (max j k)
  let m := if h == 1 then 0 else if l == 0 then 1 else 2
  (m,(if i == h then 4 else 0)+(if j == h then 2 else 0)+(if k == h then 1 else 0))
def rules := ((allWords 3).filter fun r => (r.filter rb).length == 2).map fun r =>
  let p := (r.filter fun t => !(rb t)).map pairWord
  (p[0]!, p[1]!, rainMask (r.filter rb))

def size (s : Nat) := ((List.range 6).filter s.testBit).length
def sizes := ((List.range 64).map size).toArray
def subsets := (List.range 64).mergeSort fun a b => sizes[a]! >= sizes[b]!
def choices (a b c : Nat) :=
  let m := #[codes[a]!,codes[b]!,codes[c]!]
  let rs := rules.filterMap fun (p,q,r) =>
    if m[p.1]!.testBit p.2 && m[q.1]!.testBit q.2 then some r else none
  subsets.filter fun x => rs.all fun r => (x &&& r) != r

def all32 := List.range 32
def cube {α : Type} (f : Nat → Nat → Nat → α) : Array α :=
  (all32.flatMap fun i => all32.flatMap fun j => all32.map fun k => f i j k).toArray
def at3 (i j k : Nat) := 1024*i + 32*j + k
def opts := cube choices
def mx := opts.map fun r => sizes[r.head!]!
def safe (i j k l : Nat) :=
  let z := i+64*j+4096*k+262144*l
  four.all fun r => (z &&& r) != r

-- SIMD operations on natural numbers, one 13-bit digit per test.
def pack (f : Test → Nat) := tests.foldl (fun s t => (s <<< 13)+f t) 0
def flags := pack (fun _ => 4096)
def cut := pack (fun t => 4096-1-upper t)
def ct (r : Word) := pack fun t => six t r
def pair (i j : Nat) :=
  let x := ct (i,i,j)
  let y := ct (i,j,j)
  codes.map fun m => ([1,2,4].filter m.testBit).length*x + ([3,5,6].filter m.testBit).length*y
def p0 := pair 0 1
def p1 := pair 0 2
def p2 := pair 0 3
def p3 := pair 1 2
def p4 := pair 1 3
def p5 := pair 2 3
def triple := #[(0,1,2),(0,1,3),(0,2,3),(1,2,3)]
def rt := triple.map fun r => ((List.range 7).map fun i => i*(ct r)).toArray
def pts : List Word :=
  [(0,0,1),(0,1,1),(0,0,2),(0,2,2),(0,0,3),(0,3,3),(1,1,2),(1,2,2),
   (1,1,3),(1,3,3),(2,2,3),(2,3,3)]
def validBounds := tests.all fun t =>
  upper t < 4096 && 4*(pts.map (six t)).sum + 6*(triple.toList.map (six t)).sum < 4096

@[inline] def join (x y : Nat) : Nat :=
  let m := ((x + flags - y) &&& flags)
  let lo := m - (m >>> 12)
  (lo &&& (x ^^^ y)) ^^^ y
@[inline] def good (x : Nat) := (x &&& flags) == 0

-- For E,E,E only, the following full assignments may attain equality.
def exceptions (a b c d e f i j k l : Nat) : Bool :=
  let v := [codes[a]!,codes[b]!,codes[c]!,codes[d]!,codes[e]!,codes[f]!,i,j,k,l]
  v == [22,104,104,22,22,0,63,63,63,0] || v == [104,22,22,104,104,0,63,63,0,63]

def exactScore (a b c d e f : Nat) : Bool :=
  let r := at3 a b d
  let s := at3 a c e
  let t := at3 b c f
  let u := at3 d e f
  let j0 := rt[0]!
  let j1 := rt[1]!
  let j2 := rt[2]!
  let j3 := rt[3]!
  let price := cut + p0[a]! + p1[b]! + p2[c]! + p3[d]! + p4[e]! + p5[f]!
  let zz := j3[mx[u]!]!
  let yy := j2[mx[t]!]! + zz
  let xx := j1[mx[s]!]! + yy
  opts[r]!.all fun i =>
    let one := price + j0[sizes[i]!]!
    good (one + xx) || opts[s]!.all fun j =>
      let two := one + j1[sizes[j]!]!
      good (two + yy) || opts[t]!.all fun k =>
        let three := two + j2[sizes[k]!]!
        good (three + zz) || opts[u]!.all fun l =>
          good (three + j3[sizes[l]!]!) || !safe i j k l ||
            (exceptions a b c d e f i j k l &&
              good (three + j3[sizes[l]!]! - pack (fun t => if t == (E,E,E) then 1 else 0)))

-- Condition on b,c,d,e. No triangle reads both a and f.
def sum0 := cube fun b d a => p0[a]! + rt[0]![mx[at3 a b d]!]!
def sum1 := cube fun c e a => rt[1]![mx[at3 a c e]!]!
def sum2 := cube fun b c f => p5[f]! + rt[2]![mx[at3 b c f]!]!
def sum3 := cube fun d e f => rt[3]![mx[at3 d e f]!]!
def test (b c d e : Nat) : Bool := Id.run do
  let base := cut + p1[b]! + p2[c]! + p3[d]! + p4[e]!
  let q0 := at3 b d 0
  let q1 := at3 c e 0
  let q2 := at3 b c 0
  let q3 := at3 d e 0
  let mut top := 0
  for f in [:32] do
    top := join top (sum2[q2+f]! + sum3[q3+f]!)
  for a in [:32] do
    let x := base + sum0[q0+a]! + sum1[q1+a]!
    if !(good (x + top)) then
      for f in [:32] do
        if !(good (x + sum2[q2+f]! + sum3[q3+f]!)) then
          if !exactScore a b c d e f then return false
  return true

def block (b : Nat) := all32.all fun c => all32.all fun d => all32.all fun e => test b c d e
def params := tests.length == 92 && codes.size == 32 && four.length == 24 &&
  rules.length == 36 && validBounds && opts.all (fun x => !x.isEmpty)
end Four

namespace Four
def three := all32.all fun a => all32.all fun b => all32.all fun c =>
  let v := [codes[a]!,codes[b]!,codes[c]!]
  let n := (v.map fun m => ([1,2,3,4,5,6].filter m.testBit).length).sum + mx[at3 a b c]!
  n < 15 || (n == 15 && (v == [22,104,22] || v == [104,22,104]))
end Four
