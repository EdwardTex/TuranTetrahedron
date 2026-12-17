import Std
namespace ChainAudit
abbrev V := Array Int
def forms (r : V) : V :=
  let c := r[0]!
  let b := r[1]!
  let f := r[2]!
  let t := r[3]!
  let z := r[4]!
  let y := z+t+r[5]!
  let d := f+y-c
  #[d,d-f,d-2*z,d-2*z-f,d-2*z-2*t,d-2*z-2*t-f,d-2*y,d-2*y-f,
    d-2*z-t,d-2*z-t-f,d-b,d-t,d-t-b]
def cube (x : Int) := (max x 0)^3
def sq (x : Int) := (max x 0)^2
def val (r : V) : Int :=
  let c := r[0]!
  let b := r[1]!
  let t := r[3]!
  let a := r[2]!+t+r[4]!+r[5]!
  let l := forms r
  let m := l.map cube
  let gain := m[0]!-m[1]!-m[2]!+m[3]!+m[4]!-m[5]!-m[6]!+m[7]!+
    6*t*(sq l[8]!-sq l[9]!)+2*(m[0]!-m[10]!-m[11]!+m[12]!)
  10*(a+b+c)^3 - 9*(gain+12*a*b*c+6*(a*a*c+b*b*a+c*c*b))

def plus (a b : V) : V := Array.zipWith (· + ·) a b
def pol (x y z : V) : Int :=
  val (plus (plus x y) z) - val (plus x y) - val (plus x z) - val (plus y z) +
  val x + val y + val z

def leaf (r : Array V) : Bool := Id.run do
  let rows := r.map forms
  for i in [:13] do
    if rows.any (fun v => v[i]! < 0) && rows.any (fun v => v[i]! > 0) then return false
  let mut budget := r.map (fun x => 6*val x)
  let mut ok := true
  for i in [:6] do
    for j in [i:6] do
      for k in [j:6] do
        let w := pol r[i]! r[j]! r[k]!
        if w < 0 then
          if i == k then return false
          ok := false
          for l in #[i,j,k] do
            budget := budget.set! l (budget[l]! + (if i == j || j == k then w else 2*w))
  if ok || budget.all (fun x => x ≥ 0) then return true
  for i in [:6] do
    for j in [i:6] do
      for k in [j:6] do
        for l in [k:6] do
          let x := r[i]!
          let y := r[j]!
          let z := r[k]!
          let u := r[l]!
          if pol x y z + pol x y u + pol x z u + pol y z u < 0 then return false
  return true

def divides (x y z : V) : Bool := Id.run do
  for a in [1:8] do
    for b in [1:8] do
      if Array.zipWith (fun i j => (a:Int)*i+(b:Int)*j) x y == z then return true
  return false

theorem clamp (x k r : Int) (hr : 0 ≤ r) (hk : r ≤ k) :
    2*x*r-r*r ≤ sq x - sq (x-k) := by
  have nn (z : Int) : 0 ≤ z*z := by
    by_cases h : 0 ≤ z
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  unfold sq
  by_cases hx : x ≤ 0
  · rw [Int.max_eq_right hx, Int.max_eq_right (show x-k ≤ 0 by omega)]
    have h := Int.mul_nonpos_of_nonpos_of_nonneg hx hr
    have h' := nn r
    simp only [Int.mul_assoc, Int.pow_succ, Int.pow_zero, Int.one_mul]
    omega
  rw [Int.max_eq_left (show 0 ≤ x by omega)]
  by_cases h : x ≤ k
  · rw [Int.max_eq_right (show x-k ≤ 0 by omega)]
    have w := nn (x-r)
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc] at *
    rw [Int.mul_comm r x] at w
    omega
  rw [Int.max_eq_left (show 0 ≤ x-k by omega)]
  have w := Int.mul_nonneg (show 0 ≤ k-r by omega) (show 0 ≤ x+x-k-r by omega)
  simp only [Int.pow_succ,Int.pow_zero,Int.one_mul, Int.mul_assoc,Int.mul_add,Int.mul_sub,Int.sub_mul] at *
  rw [Int.mul_comm r k, Int.mul_comm r x, Int.mul_comm k x] at w
  rw [Int.mul_comm k x]
  omega

end ChainAudit
open ChainAudit
def main : IO Unit := do
  let h ← IO.FS.Handle.mk "tree.tsv" .read
  let base := (Array.range 6).map fun i => (Array.range 6).map fun j => if i == j then (1:Int) else 0
  let mut todo := [base]
  let mut count := 0
  for _ in [:8483] do
    let (r::rest) := todo | throw (IO.userError "tree")
    let some v := ((← h.getLine).trim.splitOn " ").mapM String.toNat? | throw (IO.userError "format")
    if v == [0] then
      unless leaf r do throw (IO.userError "leaf failed")
      count := count+1
      todo := rest
    else
      let 1::i::j::w := v | throw (IO.userError "branch")
      let q := w.toArray.map Int.ofNat
      unless i < j && j < 6 && divides r[i]! r[j]! q do throw (IO.userError "invalid split")
      todo := (r.set! i q)::(r.set! j q)::rest
  unless count == 4242 && todo.isEmpty && (← h.getLine).isEmpty do throw (IO.userError "unexpected length")
  IO.println "Lean verified all 4242 cones"
