import Std
namespace Oriented
def s : Int := 10^12
def upper : Int := 555556531376155837451266
def den : Int := 10^24
def value (x y z : Int) : Int := s*s*x + 20*s*y + 20*z
theorem bracket : 5*den < 9*upper ∧ 9*10^6*upper < (5*10^6+9)*den := by decide
theorem stationary (d u w : Int) (h : 9*d ≥ 5*u) (hw : w ≥ 0) :
    0 ≤ w*(9*d-5*u) := Int.mul_nonneg hw (by omega)
theorem split (a b c : Int) : (a+b+c)*(a+b+c) =
    a*(a+b+c)+b*(a+b+c)+c*(a+b+c) := by simp only [Int.add_mul]
theorem weighted (v w : Int) (hv : v ≤ 20*upper) (hw : 0 ≤ w) :
    w*v ≤ w*(20*upper) := Int.mul_le_mul_of_nonneg_left hv hw
theorem sample (n : Int) :
    n*n*n - n*(n-1)*(n-2) = 3*n*n-2*n := by
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_one]
  rw [Int.mul_comm n 2, Int.mul_comm n (2*n), Int.mul_assoc 2 n n]
  omega
end Oriented
open Oriented
def main : IO Unit := do
  let f ← IO.FS.Handle.mk "rows.tsv" .read
  let mut hits := 0
  for i in [:689] do
    let [a,b,c,d] := (← f.getLine).trim.splitOn " " | throw (IO.userError "bad row")
    let some x := b.toInt? | throw (IO.userError "bad density")
    let some y := c.toInt? | throw (IO.userError "bad stationary term")
    let some z := d.toInt? | throw (IO.userError "bad squares")
    let v := value x y z
    unless a.toNat? == some i && decide (v ≤ 20*upper) do throw (IO.userError s!"failed at {i}")
    if v == 20*upper then
      if i != 528 then throw (IO.userError "unexpected equality")
      hits := hits+1
  unless hits == 1 && (← f.getLine).isEmpty do throw (IO.userError "wrong number of rows")
  IO.println "689 integer comparisons passed. Unique tight row 528."
