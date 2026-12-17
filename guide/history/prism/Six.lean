import Std
namespace Six
abbrev Path := Nat × Nat × Nat
abbrev Square := Nat × Nat × Nat × Nat
def rows : List (List Nat) := [[0, 1, 0, 0, 1, 1], [1, 0, 1, 0, 1, 0], [1, 0, 0, 1, 0, 1], [0, 0, 1, 1, 1, 0], [1, 1, 1, 0, 0, 0], [0, 1, 0, 1, 0, 1]]
def arc (i j : Nat) : Nat := (rows[i]?.getD [])[j-6]?.getD 2
def side (n : Nat) := List.range 6 |>.map (· + n)
def pairs (n : Nat) := (side n).flatMap fun i => ((side n).filter (i < ·)).map (i, ·)
def squares : List Square := (pairs 0).flatMap fun (i,j) =>
  (pairs 6).filterMap fun (a,b) =>
    if arc i a == arc j b && arc i b == arc j a && arc i a != arc i b
    then some (i,j,a,b) else none
def paths (s : Square) : List Path :=
  let (i,j,a,b) := s
  [(i,j,a),(i,j,b),(i,a,b),(j,a,b)]
def deletes : List Path := [
  (0,1,7),
  (0,2,6),
  (0,2,9),
  (0,3,9),
  (0,4,10),
  (0,6,11),
  (0,8,11),
  (1,2,9),
  (1,5,8),
  (1,5,11),
  (1,6,9),
  (1,7,10),
  (2,3,6),
  (2,4,7),
  (2,8,11),
  (2,10,11),
  (3,4,9),
  (3,4,10),
  (3,5,10),
  (3,7,8),
  (4,5,6),
  (4,8,9),
  (5,6,7),
  (5,8,11),
  (5,9,10)]
def pack : List (Square × Nat) := [
  ((0,1,6,7),2),
  ((0,1,6,11),2),
  ((0,1,7,8),2),
  ((0,1,8,11),2),
  ((0,2,6,7),1),
  ((0,2,6,10),3),
  ((0,2,7,9),3),
  ((0,2,9,10),1),
  ((0,3,7,8),2),
  ((0,3,7,9),1),
  ((0,3,8,11),1),
  ((0,3,9,11),3),
  ((0,4,6,10),1),
  ((0,4,6,11),2),
  ((0,4,8,10),3),
  ((0,4,8,11),1),
  ((0,5,9,10),3),
  ((1,2,8,9),2),
  ((1,2,8,11),2),
  ((1,2,9,10),2),
  ((1,2,10,11),2),
  ((1,3,6,9),3),
  ((1,4,7,10),3),
  ((1,5,6,7),1),
  ((1,5,6,9),1),
  ((1,5,6,11),2),
  ((1,5,7,8),2),
  ((1,5,7,10),1),
  ((1,5,8,9),2),
  ((1,5,9,10),1),
  ((1,5,10,11),2),
  ((2,3,6,8),3),
  ((2,3,6,10),1),
  ((2,3,8,11),1),
  ((2,3,10,11),2),
  ((2,4,7,9),1),
  ((2,4,7,11),3),
  ((2,4,8,9),2),
  ((2,4,8,11),1),
  ((2,5,6,7),3),
  ((3,4,6,9),1),
  ((3,4,6,10),3),
  ((3,4,7,9),3),
  ((3,4,7,10),1),
  ((3,5,7,8),2),
  ((3,5,7,10),2),
  ((3,5,8,11),2),
  ((3,5,10,11),2),
  ((4,5,6,9),2),
  ((4,5,6,11),2),
  ((4,5,8,9),2),
  ((4,5,8,11),2)]
def load (p : Path) := (pack.map fun (s,k) => if (paths s).contains p then k else 0).sum
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
theorem degree :
    ((side 0).all fun i => ((side 6).map (arc i)).sum == 3) = true ∧
    ((side 6).all fun j => ((side 0).map (fun i => arc i j)).sum == 3) = true := by decide +kernel
theorem cover : squares.length = 53 ∧ deletes.length = 25 ∧
    (squares.all fun s => (paths s).any deletes.contains) = true := by decide +kernel
theorem dual : (pack.map Prod.snd).sum = 100 ∧
    (pack.all fun x => squares.contains x.1) = true ∧
    ((squares.flatMap paths).eraseDups.all fun p => load p ≤ 4) = true := by decide +kernel
#print axioms degree
#print axioms cover
#print axioms dual
end Six
