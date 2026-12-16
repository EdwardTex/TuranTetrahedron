import Lean
open Lean Elab Term

elab "asciiFile " f:str : term => do
  let raw ← IO.FS.readFile f.getString
  return mkStrLit raw

namespace Cover7
abbrev V := Fin 7
abbrev T := V × V × V
abbrev Q := V × V × V × V

def charAt (s : String) (i : Nat) : Nat := (s.get ⟨i⟩).toNat - 33
def word (s : String) (i : Nat) : Nat :=
  let b := i * 6
  charAt s b + 90 * (charAt s (b+1) + 90 * (charAt s (b+2) +
     90 * (charAt s (b+3) + 90 * (charAt s (b+4) + 90 * charAt s (b+5)))))

def permText : String := asciiFile "perms.dat"
def maskText : String := asciiFile "rows.dat"
def sixText : String := asciiFile "six.dat"
def sevenText : String := asciiFile "seven.dat"

def vertex (p : Fin 5040) (i : V) : V :=
  ⟨(word permText p.val / 7^i.val) % 7, Nat.mod_lt _ (by decide)⟩
def six (r : Nat) := word maskText r
def seven (r : Nat) := word maskText (964+r)

def tri (t : Nat) : T :=
  let l := ((List.finRange 7).flatMap fun c =>
    (List.finRange 7).flatMap fun a =>
      (List.finRange 7).filterMap fun b =>
       if a < b ∧ b < c then some (a,b,c) else none)
  l[t]?.getD (0,0,0)

def quad (small : Bool) (t : Nat) : Q :=
  let l := ((List.finRange 7).flatMap fun a =>
    (List.finRange 7).flatMap fun b =>
      (List.finRange 7).flatMap fun c =>
        (List.finRange 7).filterMap fun d =>
          if a < b ∧ b < c ∧ c < d ∧ (small = false ∨ d < 6) then some (a,b,c,d) else none)
  l[t]?.getD (0,0,0,0)

def pos (i j k : V) : Nat :=
  let a := min i.val (min j.val k.val)
  let c := max i.val (max j.val k.val)
  let b := i.val+j.val+k.val-a-c
  c*(c-1)*(c-2)/6 + a*(2*c-1-a)/2 + b - a - 1

def pidx (p : Fin 5040) (t : Nat) :=
  let (a,b,c) := tri t
  pos (vertex p a) (vertex p b) (vertex p c)

def triples := Vector.ofFn (n:=35) (fun t => tri t.val)
def table := Vector.ofFn (n:=5040) (fun p =>
  Vector.ofFn (n:=35) fun t =>
    let (a,b,c) := triples[t.val]
    pos (vertex p a) (vertex p b) (vertex p c))

def badAt (m : Nat) (q : Q) : Bool :=
  let (a,b,c,d) := q
  m.testBit (pos a b c) && m.testBit (pos a b d) &&
  m.testBit (pos a c d) && m.testBit (pos b c d)

def quads (small : Bool) := Vector.ofFn (n:=64) (fun q => quad small q.val)
def q6 := quads true
def q7 := quads false

def sweep (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => f k && sweep f k

def verify (small : Bool) (m code : Nat) : Bool :=
  if q : code < 64 then
    decide (code-1 < if small then 15 else 35) &&
    badAt m ((if small then q6 else q7)[code-1]'(by omega))
  else
    let r := (code-64)/5040
    let p := (code-64)%5040
    let g := (if small then six r else seven r)
    let row := table[p]'(Nat.mod_lt _ (by decide))
    decide (r < if small then 964 else 1295600) &&
    (!small || vertex ⟨p,Nat.mod_lt _ (by decide)⟩ 6 == 6) &&
    sweep (fun t => if h : t < 35 then m.testBit t == g.testBit row[t] else false)
      (if small then 20 else 35)

def check6 (m : Nat) : Bool := verify true m (word sixText m)
def check7 (m : Nat) : Bool :=
  verify false (2^20 * (m%32768) + six (m/32768)) (word sevenText m)
end Cover7
