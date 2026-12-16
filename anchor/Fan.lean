import Std
/-! Independent integer checker of the entire polar-coefficient certificate.
    Input characters are consumed in preorder. Invalid indices fail closed. -/
namespace Fan
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

structure Ray where
  x : Int
  y : Int
  z : Int
  u : Int
  v : Int
  w : Int
  deriving Inhabited

instance : Add Ray := ⟨fun p q =>
  ⟨p.x+q.x, p.y+q.y, p.z+q.z, p.u+q.u, p.v+q.v, p.w+q.w⟩⟩

def gap (c d : Int) (m : Nat) (p : Ray) : Int :=
  let x := p.x
  let y := p.y
  let z := p.z
  let u := p.u
  let v := p.v
  let w := p.w
  let b := u+v+w
  let t := x+y+z+b
  let a := if m.testBit 0 then 0 else x
  let e := if m.testBit 1 then 0 else y
  let f := if m.testBit 2 then 0 else z
  let av := (2*a*e+2*e*f+f*f)*u + (2*e*f+2*f*a+a*a)*v + (2*f*a+2*a*e+e*e)*w
  let va := (2*u*v+2*v*w+w*w)*a + (2*v*w+2*w*u+u*u)*e + (2*w*u+2*u*v+v*v)*f
  1400*t*t*t - 7560*(x*x*y+y*y*z+z*z*x+2*x*y*z)
    - 3*(2520-c)*b*(2*x*y+2*y*z+z*z)
    - 3*c*(av+va+(x+y+z-a-e-f)*b*b) - d*b*b*b

def polar (g : Ray → Int) (a b c : Ray) :=
  g (a+b+c) - g (a+b) - g (a+c) - g (b+c) + g a + g b + g c

def leaf (g : Ray → Int) (r : Array Ray) : Bool := Id.run do
  for i in [0:6] do
    for j in [i:6] do
      for k in [j:6] do
        if polar g r[i]! r[j]! r[k]! < 0 then return false
  return true

def readTree (data : Array Nat) (g : Ray → Int) :
    Nat → Nat → Array Ray → Option Nat
  | 0, _, _ => none
  | fuel+1, pos, r => do
    let ch ← data[pos]?
    if ch == 46 then
      if leaf g r then return pos+1 else none
    else
      if ch < 65 then none else
      let i := (ch-65)/6
      let j := (ch-65)%6
      if i >= j then none else
      let w := r[i]! + r[j]!
      let p ← readTree data g fuel (pos+1) (r.set! i w)
      readTree data g fuel p (r.set! j w)

def start (i j : Nat) : Array Ray :=
  let e : Array Ray := #[⟨1,0,0,0,0,0⟩,⟨0,1,0,0,0,0⟩,⟨0,0,1,0,0,0⟩]
  #[e[i]!, e[i]!+e[j]!, ⟨1,1,1,0,0,0⟩, ⟨0,0,0,1,0,0⟩,
    ⟨0,0,0,0,1,0⟩, ⟨0,0,0,0,0,1⟩]

def check (data : Array Nat) : Option Bool := do
  let mut pos := 0
  for (c,d) in ([(0,1344),(1320,1344),(1890,945),(2520,0)] : List (Int × Int)) do
    for m in [0:8] do
      if (c == 0 && m != 0) || (c == 2520 && m == 0) then continue
      for i in [0:3] do
        for j in [0:3] do
          if i != j then
            pos ← readTree data (gap c d m) 31 pos (start i j)
  return pos+1 == data.size && data[pos]? == some 10

def certificate := ((include_str "trees.txt").toList.map Char.toNat).toArray
theorem verified : check certificate = some true := by native_decide
#print axioms verified
end Fan
