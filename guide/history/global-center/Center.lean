import Std
namespace Center
def t : Int := 6145060058718480382347043902
def p : Int := 19372936104342592687223780710884803
def r : Int := 34752152070967684480658640976193621
def a (l h : Int) := 557460049*h-1000000000*l
def b (l h : Int) := 1000000000*(h-l)
theorem compare : 5*r < 9*p ∧ 37257639502403521*p < 20769645316548114*r := by decide
theorem positive (x y A B : Int) (hy : 0 < y) (hb : 0 < B)
    (ok : A*r ≤ B*p) (gt : p*y < x*r) : 0 < x*B-y*A := by
  have m := Int.mul_le_mul_of_nonneg_left ok (Int.le_of_lt hy)
  have i := Int.mul_lt_mul_of_pos_right gt hb
  rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm y B] at m
  rw [Int.mul_right_comm x r B] at i
  have j : y*A*r < x*B*r := by
    rw [Int.mul_assoc B y p, Int.mul_comm y p, ← Int.mul_assoc B p y, Int.mul_comm B p,
      Int.mul_right_comm p B y] at m
    exact Int.lt_of_le_of_lt m i
  exact Int.sub_pos_of_lt (Int.lt_of_mul_lt_mul_right j (by decide : 0 ≤ r))
theorem correction (x y l h k : Int) :
    x*(b l h+35*t)-y*(a l h+t*k) =
      (x*b l h-y*a l h)+t*(35*x-y*k) := by
  simp only [Int.mul_add, Int.mul_sub]
  rw [Int.mul_left_comm y t k, Int.mul_left_comm x 35 t, Int.mul_comm x t,
    ← Int.mul_assoc 35 t x, Int.mul_comm 35 t, Int.mul_assoc t 35 x]
  omega
end Center
open Center
def main (args : List String) : IO Unit := do
  let [file,tables] := args | throw (IO.userError "expected slacks and catalog")
  let f ← IO.FS.Handle.mk file .read
  let g ← IO.FS.Handle.mk tables .read
  let bytes ← g.read (7724+8*1295600)
  unless bytes.size == 7724+8*1295600 do throw (IO.userError "truncated catalog")
  let mut hits : Nat := 0
  let mut bad : Nat := 0
  for i in [:1295600] do
    let [u,v] := (← f.getLine).trim.splitOn " " | throw (IO.userError "two columns expected")
    let some l := u.toInt? | throw (IO.userError "bad low numerator")
    let some h := v.toInt? | throw (IO.userError "bad high numerator")
    let mut k : Int := 0
    for j in [:8] do
      let mut z := bytes[7724 + 8*i + j]!.toNat
      for w in [:8] do
        if z % 2 == 1 then
          if 8*j+w ≥ 35 then throw (IO.userError "bad mask")
          k := k+1
        z := z/2
    let A := a l h + t*k
    let B := b l h + 35*t
    unless B > 0 ∧ A*r ≤ B*p do throw (IO.userError s!"failed at {i}")
    if 9*A > 5*B then bad := bad+1
    if A*r == B*p then
      unless i == 723008 do throw (IO.userError "unexpected equality")
      hits := hits+1
  unless hits == 1 && (← f.getLine).isEmpty do throw (IO.userError "hit or size mismatch")
  IO.println s!"Lean PASS 1295600 corrected rows, equality 723008, negative at 5/9 {bad}"
