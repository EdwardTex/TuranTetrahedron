import Std
namespace Region

structure V where
  a : Int
  b : Int
  c : Int

instance : Add V where
  add x y := ⟨x.a+y.a,x.b+y.b,x.c+y.c⟩

-- Pair mass x >= y. Divide by 72 to recover the density contribution.
def pair (x y r t : Int) (special : Bool) : Int :=
  216*x*y*(x*r+y*t) -
   (if special then 9*x*y*y*(16*r*t-r-t) else 108*x*y*y*r*t)

-- o.a etc. are 1 for cyclic, 0 for countercyclic.
def f (o : V) (low : Bool) (v : V) : Int :=
  let a := v.a
  let b := v.b
  let c := v.c
  let s := a+b+c
  let score := 432*a*b*c + pair a b o.a (1-o.b) low +
     pair a c (1-o.a) o.c false + pair b c o.b (1-o.c) false
  let bad := if o.a == o.b && o.b == o.c then 0 else 72*s*s*s
  360*(40*s*s*s-score)-bad-24*s*((a-b)*(a-b)+(a-c)*(a-c)+(b-c)*(b-c))

def six (g : V → Int) (x y z : V) : Int :=
  g (x+y+z) - g (x+y) - g (x+z) - g (y+z) + g x + g y + g z

def check (g : V → Int) (x y z : V) (depth : Nat) : Bool :=
  let vs := [x,y,z]
  if vs.all (fun i => vs.all (fun j => vs.all (fun k => decide (0 ≤ six g i j k)))) then true
  else match depth with
    | 0 => false
    | d+1 =>
      check g (x+x) (x+y) (x+z) d && check g (y+y) (x+y) (y+z) d &&
      check g (z+z) (x+z) (y+z) d && check g (x+y) (x+z) (y+z) d

def ok (o : V) : Bool :=
  let v : V := ⟨42,0,0⟩
  let w : V := ⟨21,21,0⟩
  let x : V := ⟨14,14,14⟩
  let y : V := ⟨30,6,6⟩
  let z : V := ⟨18,18,6⟩
  check (f o true) v w z 8 && check (f o true) v y z 8 &&
  check (f o false) x y z 8

def allCases : Bool :=
  let bits : List Int := [0,1]
  bits.all (fun a => bits.all (fun b => bits.all (fun c => ok ⟨a,b,c⟩)))

set_option maxHeartbeats 12000000 in
theorem verified : allCases = true := by decide +kernel
#print axioms verified
end Region
