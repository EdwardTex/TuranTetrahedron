import Std

namespace Sharp

def mix (a b d f x y z w t : Int) : Int :=
  (a-b-d-f)*x+b*y+d*z+f*w+t

theorem expand (a b d f x y z w t : Int) :
    mix a b d f x y z w t = a*x + b*(y-x) + d*(z-x) + f*(w-x) + t := by
  simp only [mix, Int.sub_mul, Int.mul_sub]
  omega

theorem positive (a b d f u t : Int) (ha : 0 < a) (hu : 0 < u) (ht : 0 ≤ t) :
    0 < mix a b d f u u u u t := by
  rw [expand]
  have h := Int.mul_pos ha hu
  simp only [Int.sub_self, Int.mul_zero, Int.add_zero]
  omega

theorem twoHeavy (s t : Int) : 4*s*t ≤ (s+t)*(s+t) := by
  have h : 0 ≤ (s-t)*(s-t) := by
    by_cases h : 0 ≤ s-t
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.mul_assoc] at *
  rw [Int.mul_comm t s] at h ⊢
  omega

end Sharp

open Sharp

def main : IO Unit := do
  let file ← IO.FS.Handle.mk "eval.tsv" .read
  let mut neg := 0
  for i in [:16404] do
    let some v := ((← file.getLine).trim.splitOn " ").mapM String.toInt?
      | throw (IO.userError "invalid number")
    let #[flag] := (v.take 1).toArray | throw (IO.userError "empty")
    let r := v.toArray
    unless r.size == 109 && (flag == 0 || flag == 1) do throw (IO.userError "format")
    let mut total : Int := 0
    for j in [:12] do
      let k := 1+9*j
      unless r[k]! ≥ flag do throw (IO.userError "lambda")
      for l in [k+4:k+8] do
        unless r[l]! == -5 || r[l]! == 4 do throw (IO.userError "indicator")
      total := total + mix r[k]! r[k+1]! r[k+2]! r[k+3]! r[k+4]! r[k+5]! r[k+6]! r[k+7]! r[k+8]!
    if total > 0 then throw (IO.userError s!"positive sum at {i}")
    if total < 0 then neg := neg+1
  unless neg == 6814 do throw (IO.userError "negative count")
  unless (← file.getLine).isEmpty do throw (IO.userError "extra rows")
  IO.println s!"Lean integer row audit: 16404 rows, {neg} negative."
