import Std
/- Run on the decimal integer slack numerators emitted by verify.py. -/
namespace Audit
def low : Int := 557328041
def scale : Int := 1000000000
def p : Int := 2841313278933762685
def r : Int := 5098099901307796516
def left (l h : Int) : Int := (low*h-scale*l)*r
def right (l h : Int) : Int := scale*(h-l)*p
def valid (l h : Int) : Prop := 0 < l ∧ l < h ∧ left l h ≤ right l h
instance (l h : Int) : Decidable (valid l h) := by unfold valid; infer_instance
theorem positive (a b l h : Int) (good : valid l h) (hb : 0 < b)
    (above : p*b < a*r) :
    0 < (scale*b-a*scale)*l + (a*scale-low*b)*h := by
  obtain ⟨_,lt,cmp⟩ := good
  have d := Int.mul_pos (show 0 < scale by decide) (show 0 < h-l by omega)
  unfold left right at cmp
  have m := Int.mul_le_mul_of_nonneg_left cmp (Int.le_of_lt hb)
  have n := Int.mul_lt_mul_of_pos_right above d
  have i : (scale*b-a*scale)*l + (a*scale-low*b)*h =
      a*(scale*(h-l)) - b*(low*h-scale*l) := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    omega
  rw [i]
  rw [←Int.mul_assoc, ←Int.mul_assoc, Int.mul_comm b (scale*(h-l)), Int.mul_right_comm (scale*(h-l)) b p,
      Int.mul_comm (scale*(h-l)) p, Int.mul_right_comm p (scale*(h-l)) b] at m
  rw [Int.mul_right_comm a r] at n
  have hr : 0 < r := by decide
  have j : (b*(low*h-scale*l))*r < (a*(scale*(h-l)))*r := by omega
  exact Int.sub_pos_of_lt (Int.lt_of_mul_lt_mul_right j (Int.le_of_lt hr))
def lowSlack : Int := 18045225717246933723744
def highSlack : Int := 54162878936976811944000000000
theorem tight : valid lowSlack highSlack ∧
    left lowSlack highSlack = right lowSlack highSlack := by decide +kernel
#print axioms tight
end Audit
open Audit
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected a slack file")
  let f ← IO.FS.Handle.mk file .read
  let mut hit := false
  for i in [:1295600] do
    let [x,y] := (← f.getLine).trim.splitOn " " | throw (IO.userError "two columns expected")
    let some l := x.toInt? | throw (IO.userError "bad low numerator")
    let some h := y.toInt? | throw (IO.userError "bad high numerator")
    unless valid l h do throw (IO.userError s!"row failed {i}")
    if left l h = right l h then
      if i == 916 && l == lowSlack && h == highSlack then hit := true
  unless hit do throw (IO.userError "no equality at 916")
  unless (← f.getLine).isEmpty do throw (IO.userError "extra data")
  IO.println "Lean replay passed for all 1295600 rows with equality at 916"
