import Std

namespace Swap
def d := [0,1,2]
def pairs := [(0,1),(0,2),(1,2)]
def bit (i j k : Nat) : Nat := 1 <<< (9*i+3*j+k)
def face (m i j k : Nat) := (m &&& bit i j k) != 0
def bans (s : List Nat) := s.flatMap fun i => s.flatMap fun j =>
  s.flatMap fun k => s.map fun l =>
    bit i j k ||| bit i j l ||| bit i k l ||| bit j k l
def legal (bs : List Nat) (m : Nat) := bs.all fun v => (m &&& v) != v
def raw (i j : Nat) := [bit i i j,bit i j i,bit j i i]
def code (m i j : Nat) :=
  (raw i j).foldl (fun x y => 2*x + if (m &&& y) == 0 then 0 else 1) 0
def all (t : List Nat) : List Nat :=
  t.foldl (fun a b => a ++ a.map (· ||| b)) [0]
def two (i j : Nat) := (all (raw i j ++ raw j i)).filter (legal (bans [i,j]))
def delta (m i j k : Nat) (right : Bool) : Int :=
  let f := fun a b => if (if right then face m a b k else face m k a b) then (1:Int) else 0
  f i j - f j i
def constant (c : Nat) := c == 0 || c == 7
def agrees (m : Nat) (r : Array Int) (i j : Nat) :=
  [true,false].all fun b => delta m i j i b * r[j]! == delta m i j j b * r[i]!
def localCheck := (two 0 1).all fun m =>
  let x := code m 0 1
  let y := code m 1 0
  let same := constant x && constant y
  (!agrees m #[1,1] 0 1 || same) &&
  (!agrees m #[1,-1] 0 1 || same || (x == y && [1,2,3,4,6].contains x))

def rbs := all [bit 0 1 2,bit 0 2 1,bit 1 0 2,bit 1 2 0,bit 2 0 1,bit 2 1 0]
def tripleBans := bans d
def extendOK (m z : Nat) :=
  d.all fun i => i == 2 || (d.all fun j => j == 2 || i == j ||
    (d.all fun k => k == 2 ||
      !(face m i j z && face m i k z && face m j k z)))
def three (r : Array Int) :=
  let opts := fun i j => (two i j).filter fun m => agrees m r i j
  (opts 0 1).all fun a =>
    let x := code a 0 1
    constant x || ((opts 0 2).all fun b => (opts 1 2).all fun c => rbs.all fun h =>
      let m := a ||| b ||| c ||| h
      !legal tripleBans m || !(pairs.all fun (i,j) => [true,false].all fun dir =>
        d.all fun k => delta m i j k dir == delta m i j 0 dir * r[k]!) ||
      if [1,2,4].contains x then d.all (extendOK m)
      else if r[2]! != 1 then true
      else
        let y := code m 1 2
        (y == 3 || y == 6) && code m 0 2 == 0 && code m 2 0 == 0 &&
        (rbs.map fun v => if (v &&& m) == v then 1 else 0).sum ≤ 16 &&
        (if x == 3 && y == 3 then face m 1 0 2
         else if x == 6 && y == 6 then face m 0 2 1
         else if x == 3 then face m 2 1 0 else face m 0 1 2))
def verify := (two 0 1).length == 32 && rbs.length == 64 && localCheck &&
  three #[1,-1,0] && three #[1,-1,1] && three #[1,-1,-1]
theorem restrictions : verify = true := by native_decide
#print axioms restrictions
end Swap
