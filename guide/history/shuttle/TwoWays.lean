import Base
namespace Shuttle.TwoWays
open Finset
def T (a b c : Nat) : Bool :=
  (a != b && a != c && b != c) || (a == b && c == (a+1)%3) ||
  (b == c && a == (b+1)%3) || (c == a && b == (c+1)%3)
def deleted (a b c : Nat) := a<3 && b<3 && c<9 && a==b && (a+1)%3==c%3
def tag (y i : Nat) := (i%3+3-y%3)%3
def mem (y i : Nat) := y>=3 && (i<3 || i/3==y/3)
def link (y i j : Nat) : Bool :=
  if tag y i > tag y j then oriented y j i else oriented y i j
where
  oriented (b a c : Nat) : Bool :=
    match tag b a, tag b c with
    | 0,0 => false
    | 0,1 => true
    | 0,2 => !mem b c
    | 1,1 => true
    | 1,2 => a<3 && mem b c
    | _,_ => mem b a || mem b c
def pair (i b d : Nat) : Bool :=
  if b%3=d%3 then
    tag b i==0 || (tag b i==2 && b != d &&
    (if min b d < 3 then mem (max b d) i else i/3==1))
  else if (b+1)%3=d%3 then nextPair i b d else nextPair i d b
where
  nextPair (v y z : Nat) : Bool :=
    match tag y v with
    | 0 => y>=3 && mem z v
    | 1 => true
    | _ => !mem y v
def H (i j k : Nat) : Bool :=
  if i < 12 then
    if j < 12 then
      if k < 12 then T (i%3) (j%3) (k%3) &&
        !(deleted i j k || deleted k i j || deleted j k i)
      else link (k-12) i j
    else if k < 12 then link (j-12) i k else pair i (j-12) (k-12)
  else if j < 12 then
    if k < 12 then link (i-12) j k else pair j (i-12) (k-12)
  else if k < 12 then pair k (i-12) (j-12) else
    T (i%3) (j%3) (k%3) && (min i (min j k)<15 || (i%3!=j%3 && i%3!=k%3 && j%3!=k%3))
theorem valid : (∀ i j k : Fin 21, H i j k = H j i k ∧ H i j k = H i k j) ∧
    (∀ i j k l : Fin 21, (H i j k && H i j l && H i k l && H j k l) = false) := by
  native_decide
def coeff (i : Nat) := if i < 3 || (i>=12 && i<15) then 2 else 1
def expn (i : Nat) := if i<9 then 1 else if i<15 then 0 else 4
def c (y e : Nat) :=
  ∑ i ∈ range 21, ∑ j ∈ range 21, ∑ k ∈ range 21,
    if (i>=12)==(y>=3) && (j>=12)==(y>=2) && (k>=12)==(y>=1) &&
       H i j k && expn i+expn j+expn k == e then coeff i*coeff j*coeff k else 0
theorem counts :
    c 0 0=15 ∧ c 0 1=180 ∧ c 0 2=720 ∧ c 0 3=816 ∧
    c 1 0=30 ∧ c 1 1=240 ∧ c 1 2=480 ∧ c 1 4=30 ∧ c 1 5=240 ∧ c 1 6=498 ∧
    c 2 0=60 ∧ c 2 1=240 ∧ c 2 4=120 ∧ c 2 5=480 ∧ c 2 8=60 ∧ c 2 9=246 ∧
    c 3 0=120 ∧ c 3 4=360 ∧ c 3 8=360 ∧ c 3 12=48 := by
  native_decide
theorem polynomial (t p : ℝ) :
    let a := 1-4*t
    let b := 1-p
    ((c 0 0:ℝ)*a^3+c 0 1*a^2*t+c 0 2*a*t^2+c 0 3*t^3)/27 = 5/9-16*t^3/3 ∧
    (((c 1 0:ℝ)*a^2+c 1 1*a*t+c 1 2*t^2)*b+
     (c 1 4*a^2+c 1 5*a*t+c 1 6*t^2)*p)/54 = 5/9+t^2*p/3 ∧
    (((c 2 0:ℝ)*a+c 2 1*t)*b^2+(c 2 4*a+c 2 5*t)*b*p+
      (c 2 8*a+c 2 9*t)*p^2)/108 = 5/9+t*p^2/18 ∧
    ((c 3 0:ℝ)*b^3+c 3 4*b^2*p+c 3 8*b*p^2+c 3 12*p^3)/216 = 5/9-p^3/3 := by
  obtain ⟨a,b,d,e,f,g,h,i,j,k,l,m,n,o,q,r,s,u,v,w⟩ := counts
  simp only [a,b,d,e,f,g,h,i,j,k,l,m,n,o,q,r,s,u,v,w]
  push_cast
  refine ⟨?_,?_,?_,?_⟩ <;> ring
#print axioms valid
#print axioms polynomial
