import Base
namespace Cloth.Witness
open Finset
def T (a b c : Nat) : Bool :=
  (a != b && a != c && b != c) || (a == b && c == (a+1)%3) ||
  (b == c && a == (b+1)%3) || (c == a && b == (c+1)%3)
def tag (i : Nat) := (#[0,1,4,0,2,3] : Array Nat)[i]!
def single (i j : Nat) : Bool :=
  let a := min (tag i) (tag j)
  let b := max (tag i) (tag j)
  [1,2,3,11,12,14,22,34,44].contains (10*a+b)
def J (z i j : Nat) : Bool :=
  let a := min i j
  let b := max i j
  let mask := (#[463734,715945,1660182] : Array Nat)[z]!
  mask.testBit (a*(13-a)/2+b-a)
def S (i j x : Nat) : Bool :=
  let sets : Array Nat := #[36,31,54,31,18,31,54,31,22]
  sets[i*3+j]!.testBit x
def H (i j k : Nat) : Bool :=
  if i < 6 then
    if j < 6 then
      if k < 6 then T (i%3) (j%3) (k%3) else J (k-6) i j
    else if k < 6 then J (j-6) i k else S (j-6) (k-6) i
  else if j < 6 then
    if k < 6 then J (i-6) j k else S (i-6) (k-6) j
  else if k < 6 then S (i-6) (j-6) k else false

def small (i : Nat) : Nat := if i < 3 then 1 else 0
def edge (k : Nat) := ∑ i ∈ range 6, ∑ j ∈ range 6,
  if small i+small j == k && single i j then 1 else 0
def tri (k : Nat) := ∑ i ∈ range 6, ∑ j ∈ range 6, ∑ u ∈ range 6,
  if small i+small j+small u == k && T (i%3) (j%3) (u%3) &&
      single i j && single i u && single j u then 1 else 0
def two (k : Nat) := ∑ i ∈ range 6, ∑ j ∈ range 6, ∑ z ∈ range 3,
  if small i+small j == k && J z i j then 1 else 0
def one (k : Nat) := ∑ i ∈ range 6, ∑ z ∈ range 3, ∑ v ∈ range 3,
  if small i == k && S z v i then 1 else 0
theorem counts : edge 0 = 5 ∧ edge 1 = 10 ∧ edge 2 = 6 ∧
    tri 0 = 0 ∧ tri 1 = 0 ∧ tri 2 = 0 ∧ tri 3 = 3 ∧
    two 0 = 15 ∧ two 1 = 30 ∧ two 2 = 13 ∧ one 0 = 15 ∧ one 1 = 20 := by
  native_decide
theorem valid : (∀ i j k : Fin 9, H i j k = H j i k ∧ H i j k = H i k j) ∧
    (∀ i j k l : Fin 9, (H i j k && H i j l && H i k l && H j k l) = false) := by
  native_decide
theorem polynomials (t : ℝ) :
    (edge 0:ℝ)*(1-t)^2+edge 1*t*(1-t)+edge 2*t^2=5+t^2 ∧
    ((tri 0:ℝ)*(1-t)^3+tri 1*t*(1-t)^2+tri 2*t^2*(1-t)+tri 3*t^3)/3=t^3 ∧
    (two 0:ℝ)*(1-t)^2+two 1*t*(1-t)+two 2*t^2=15-2*t^2 ∧
    (one 0:ℝ)*(1-t)+one 1*t=15+5*t := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩ := counts
  rw [a,b,c,d,e,f,g,h,i,j,k,l]
  push_cast
  refine ⟨?_,?_,?_,?_⟩ <;> ring
#print axioms valid
#print axioms polynomials
