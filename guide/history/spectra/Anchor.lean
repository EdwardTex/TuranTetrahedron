import Mathlib.Data.Real.Basic
namespace Anchor

def face (i j k : Nat) : Bool :=
  if i == j then (i+1)%3 == k
  else if j == k then (j+1)%3 == i
  else if k == i then (k+1)%3 == j
  else true

def four (a b c d : Nat) : List Bool :=
  [face a b c, face a b d, face a c d, face b c d]
def signature (x : Nat) :=
  [face 0 0 x, face 0 1 x, face 1 1 x]
def pattern (a b x y z : Nat) :=
  [face a b x,face a b y,face a b z,face a x y,face a x z,face a y z,
   face b x y,face b x z,face b y z]
def colors := [0,1,2]
def anchors := colors.flatMap fun a => colors.flatMap fun b =>
  colors.flatMap fun c => colors.filterMap fun d =>
  if four a b c d == [true,true,false,false] then some [a,b,c,d] else none
theorem roots : anchors = [[0,0,1,1],[1,1,2,2],[2,2,0,0]] := by decide +kernel
theorem decode : colors.map signature =
    [[false,true,false],[true,false,false],[false,true,true]] := by decide +kernel

def table (a b : Nat) := colors.flatMap fun x => colors.flatMap fun y =>
  colors.map fun z => (pattern a b x y z,face x y z)
def records := colors.flatMap fun a => colors.flatMap fun b => table a b
def wrong := (table 0 1).map fun t => (t.1,!t.2)
set_option maxRecDepth 12000
set_option maxHeartbeats 50000000
theorem forced : (wrong.any (fun w => records.contains w)) = false := by decide +kernel

-- Cyclic recolouring does not change the template.
theorem rotate : (colors.all fun a => colors.all fun b => colors.all fun c =>
    face ((a+1)%3) ((b+1)%3) ((c+1)%3) == face a b c) = true := by decide +kernel

#print axioms roots
#print axioms decode
#print axioms forced
#print axioms rotate
end Anchor
