import Base
open Finset
namespace Lace.Witness
def T (a b c : Nat) : Bool :=
  (a != b && a != c && b != c) || (a == b && c == (a+1)%3) ||
  (b == c && a == (b+1)%3) || (c == a && b == (c+1)%3)
def tag (o i : Nat) :=
  let c := (i%3+3-o)%3
  if c=0 then 0 else if c=1 then (if i/3=0 then 1 else 2) else (if i/3=1 then 4 else 3)
def J (o i j : Nat) :=
  let a := min (tag o i) (tag o j)
  let b := max (tag o i) (tag o j)
  [1,2,3,11,12,14,22,34,44].contains (10*a+b)
def S (i j k : Nat) : Bool :=
  if i=j then k%3 == i
  else
    let a := if (i+1)%3=j then i else j
    (k%3 == (a+1)%3) || ((k%3 == (a+2)%3) && k/3 != 1)
def missing (i j k : Nat) :=
  (i/3==0 && j/3==0 && k/3==1 && i%3==j%3 && (i+1)%3==k%3)
def H (i j k : Nat) : Bool :=
  if i < 9 then
    if j < 9 then
      if k < 9 then T (i%3) (j%3) (k%3) &&
        !(missing i j k || missing k i j || missing j k i)
      else J (k-9) i j
    else if k < 9 then J (j-9) i k else S (j-9) (k-9) i
  else if j < 9 then
    if k < 9 then J (i-9) j k else S (i-9) (k-9) j
  else if k < 9 then S (i-9) (j-9) k else T (i-9) (j-9) (k-9)

def w (i : Nat) := if i/3=0 then 2 else 1
def small (i : Nat) : Nat := if i < 6 then 1 else 0
def del (n : Nat) := ∑ i ∈ range 9, ∑ j ∈ range 9, ∑ k ∈ range 9,
  if small i+small j+small k == n && T (i%3) (j%3) (k%3) && !H i j k
  then w i*w j*w k else 0
def two (n : Nat) := ∑ i ∈ range 9, ∑ j ∈ range 9, ∑ k ∈ range 3,
  if small i+small j == n && J k i j then w i*w j else 0
def one (n : Nat) := ∑ i ∈ range 9, ∑ j ∈ range 3, ∑ k ∈ range 3,
  if small i == n && S j k i then w i else 0
def newCount := ∑ i ∈ range 3, ∑ j ∈ range 3, ∑ k ∈ range 3, if T i j k then 1 else 0
theorem counts : del 0 = 0 ∧ del 1 = 0 ∧ del 2 = 0 ∧ del 3 = 36 ∧
    two 0 = 15 ∧ two 1 = 90 ∧ two 2 = 144 ∧ one 0 = 15 ∧ one 1 = 39 ∧ newCount = 15 := by
  native_decide
theorem valid : (∀ i j k : Fin 12, H i j k = H j i k ∧ H i j k = H i k j) ∧
    (∀ i j k l : Fin 12, (H i j k && H i j l && H i k l && H j k l) = false) := by
  native_decide
theorem exactRates (t : ℝ) :
    (del 3:ℝ)*t^3 = 36*t^3 ∧
    (two 0:ℝ)*(1-3*t)^2+two 1*t*(1-3*t)+two 2*t^2=15+9*t^2 ∧
    (one 0:ℝ)*(1-3*t)+one 1*t=15-6*t := by
  obtain ⟨_,_,_,g,h,i,j,k,l,_⟩ := counts
  rw [g,h,i,j,k,l]
  push_cast
  refine ⟨?_,?_,?_⟩ <;> ring
#print axioms valid
#print axioms exactRates
