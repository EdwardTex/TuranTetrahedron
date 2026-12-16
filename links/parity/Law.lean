import Std
namespace Quartet
set_option maxHeartbeats 50000000
def cols : List Nat := [0,1,2]
def signs : List Nat := [1,2]
def arc (s c : List Nat) (i j : Nat) :=
  (c[i]!+s[min i j]!)%3 == c[j]!
def H (s c : List Nat) (i j k : Nat) :=
  !(c[i]! == c[j]! && c[i]! == c[k]!) &&
  !(arc s c i j && arc s c i k) &&
  !(arc s c j i && arc s c j k) &&
  !(arc s c k i && arc s c k j)
def num (f : Nat → Bool) := (cols.filter f).length
def sweep (f : Nat → Nat → Bool) := (cols.map fun i => num (f i)).sum
def pairs := [(0,1,2,3),(0,2,1,3),(0,3,1,2),(1,2,0,3),(1,3,0,2),(2,3,0,1)]
def law (s : List Nat) (x y a b col : Nat) :=
  let face := fun i j => H s ((([0,0,0,0].set y col).set a i).set b j)
  let left := num fun i => face i 0 x y a
  let right := num fun j => face 0 j x y b
  let odd := sweep fun i j =>
    let f := face i j
    ((f x y a != f x y b) != (f x a b != f y a b))
  (left == 1 || left == 2) && (right == 1 || right == 2) &&
  odd == 2+left+right
theorem ordered : (signs.all fun r => signs.all fun t => signs.all fun u =>
    pairs.all fun (x,y,a,b) => cols.all fun d =>
      law [r,t,u] x y a b d) = true := by decide +kernel
theorem slice : (signs.all fun r => signs.all fun t =>
    [[0,1,2],[1,0,2],[2,0,1]].all fun l =>
      (sweep fun i j => H [r,t] (([0,0,0].set l[1]! i).set l[2]! j)
        l[0]! l[1]! l[2]!) == 5) = true := by decide +kernel
#print axioms ordered
#print axioms slice
end Quartet

namespace Quartet
-- x,z,w occupy three of the four ordered positions. The two tests
-- saturate the z,w pair in the rows at positions x and u.
set_option maxHeartbeats 50000000
def checkTriple (s : List Nat) (x z w u a b : Nat) :=
  let c := (([0,0,0,0].set x a).set w b)
  let f := fun i => H s (c.set u i)
  let count := fun j k => num fun i => f i j k u
  let n := num fun j => H s (c.set x j) x z w
  let o := num fun i =>
    ((f i x z w != f i x z u) != (f i x w u != f i z w u))
  n != 2 || count z w != 2 ||
    o+2 == count x z + count x w + (f 0 x z w).toNat
theorem twoDeletions : (signs.all fun r => signs.all fun t => signs.all fun v =>
    pairs.all fun (z,w,x,u) => cols.all fun a => cols.all fun b =>
      checkTriple [r,t,v] x z w u a b && checkTriple [r,t,v] u z w x a b)
    = true := by decide +kernel
#print axioms twoDeletions
end Quartet
