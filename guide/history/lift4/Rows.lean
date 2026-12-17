import Std

def mix (a b c d e f x y z u v w t : Int) : Int :=
  (a-b-c-d-e-f)*x+b*y+c*z+d*u+e*v+f*w+t

theorem expand (a b c d e f x y z u v w t : Int) :
    mix a b c d e f x y z u v w t =
    a*x + b*(y-x) + c*(z-x) + d*(u-x) + e*(v-x) + f*(w-x) + t := by
  simp only [mix, Int.sub_mul, Int.mul_sub]
  omega

theorem positive (a b c d e f u t : Int) (ha : 0 ≤ a) (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ mix a b c d e f u u u u u u t := by
  rw [expand]
  have h := Int.mul_nonneg ha hu
  simp only [Int.sub_self, Int.mul_zero, Int.add_zero]
  omega

def main : IO Unit := do
  let file ← IO.FS.Handle.mk "rows.tsv" .read
  for i in [:3518] do
    let some v := ((← file.getLine).trim.splitOn " ").mapM String.toInt?
      | throw (IO.userError "invalid number")
    let r := v.toArray
    unless r.size == 157 do throw (IO.userError "format")
    let mut total : Int := r[0]!
    let gap : Int := if i < 752 then 613522905279 else 2347599934417492116
    let lim : Int := if i < 752 then 52848016231843 else 40929643009374248960
    for j in [:12] do
      let k := 1+13*j
      unless 0 ≤ r[k]! && r[k]! ≤ lim do throw (IO.userError "lambda")
      for l in [k+6:k+12] do
        unless r[l]! == -5 || r[l]! == 4 do throw (IO.userError "indicator")
      total := total + mix r[k]! r[k+1]! r[k+2]! r[k+3]! r[k+4]! r[k+5]! r[k+6]!
        r[k+7]! r[k+8]! r[k+9]! r[k+10]! r[k+11]! r[k+12]!
    if total > -gap then throw (IO.userError s!"bound at {i}")
  unless (← file.getLine).isEmpty do throw (IO.userError "extra rows")
  IO.println "Lean integer check passed for 752 and 2766 rows."
