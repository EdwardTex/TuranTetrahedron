import Std
namespace Joint
def w : Int := 11211659862452614090529586190643960971
def d : Int := 20112042215388754543382653567073268285
def p : Int := 11211659864687285447795003362130922478452585365
def r : Int := 20112042219411162986460404475749798998414653657
def t : Int := 6145060058718480382347043902
def scale : Int := 10^35
theorem compare : 9*p>5*r ∧ p*d<w*r ∧
  w*34752152070967684480658640976193621 < d*19372936104342592687223780710884803 ∧
  p*9*d*(10^10+2) = r*(9*10^10*w+10*d) := by decide
theorem moments : (35: Int)*2246582=78630370 ∧
  (-1018664: Int)*140+106323*630+54173*420= -52876810 ∧
  (78630370: Int)*45-52876810*25 ≥ 81*27363535 ∧
  (78630370: Int)*5-6*52876810 ≥ 5*15000000 ∧
  10^21*(15000000:Int)*10^10 ≥ 2*627*scale ∧
  10^21*(420:Int)*54173*10^10 ≥ 3*627*scale := by decide
theorem outside : (2246582: Int)*35+(106323+54173)*1190 ≤ 10^9 ∧
  4000*((9*w-5*d)*248*scale-9*d*10^30) ≥ 3*627*scale*9*d := by decide
theorem secant (x y : Int) :
  81*(78630370*x*y - 52876810*x*x - 27363535*y*y) =
  (78630370*45-52876810*25-81*27363535)*y*y +
    (9*x-5*y)*(9*78630370*y-52876810*(9*x+5*y)) := by
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
  simp only [Int.mul_left_comm x 9, Int.mul_left_comm y 9, Int.mul_left_comm x 5, Int.mul_left_comm y 5, Int.mul_left_comm x 52876810, Int.mul_left_comm y 52876810, Int.mul_left_comm x 78630370, Int.mul_left_comm y 78630370]
  rw [Int.mul_comm y x]
  omega
def faces (m : Nat) : Array Nat := Id.run do
  let mut E := #[]
  let mut b := 0
  for k in [:7] do
    for i in [:k] do
      for j in [i+1:k] do
        if m.testBit b then E := E.push (2^i+2^j+2^k)
        b := b+1
  return E
def score (E : Array Nat) : Int := Id.run do
  let mut s := (2246582:Int)*E.size
  for x in E do
    for y in E do
      if x != y then
        let z := x &&& y
        if z == 0 then s := s-1018664
        else if z &&& (z-1) == 0 then s := s+106323
        else s := s+54173
  return s
end Joint
open Joint
def main : IO Unit := do
  let f ← IO.FS.Handle.mk "joint.tsv" .read
  let mut hits := 0
  for _ in [:3089] do
    let [i,x,y,z] := (← f.getLine).trim.splitOn " " | throw (IO.userError "bad row")
    let some m := x.toNat? | throw (IO.userError "bad mask")
    let some l := y.toInt? | throw (IO.userError "bad low")
    let some h := z.toInt? | throw (IO.userError "bad high")
    let E := faces m
    let a := 557460049*h-1000000000*l+t*E.size
    let b := 1000000000*(h-l)+35*t
    let A := a+10^21*(score E-27363535)
    unless 9*a>5*b ∧ b>0 ∧ A*d≤w*b do throw (IO.userError s!"failed {i}")
    if A*d == w*b then
      if i != "373255" then throw (IO.userError "unexpected equality")
      hits := hits+1
  unless hits == 1 && (← f.getLine).isEmpty do throw (IO.userError "unexpected size")
  IO.println "Lean PASS joint incidence, 3089 rows, equality 373255"
