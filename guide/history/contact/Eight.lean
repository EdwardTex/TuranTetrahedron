import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
namespace Eight
/- On xyz with xy missing on each of three leaves, keep track of
   the three x-edges and y-edges to a fourth leaf, and that leaf's
   three edges into the original triangle. -/
def legal (a b c d : Bool) :=
  let n := a.toNat+b.toNat+c.toNat+d.toNat
  decide (2 ≤ n && n ≤ 3)
structure Row where
  x : Fin 3 → Bool
  y : Fin 3 → Bool
  e : Fin 3 → Bool
def code (n : Fin 512) : Row :=
  ⟨fun i => n.val.testBit i.val, fun i => n.val.testBit (i.val+3),
   fun i => n.val.testBit (i.val+6)⟩
def valid (r : Row) :=
  legal false (r.e 0) (r.e 1) (r.e 2) &&
  (List.finRange 3).all fun i =>
    legal false true (r.x i) (r.y i) &&
    legal true (r.x (i+1)) (r.x (i+2)) (r.e i) &&
    legal true (r.y (i+1)) (r.y (i+2)) (r.e i)
def allowed : List Nat :=
  ((List.finRange 512).filter (fun n => valid (code n))).map Fin.val
set_option maxRecDepth 10000
set_option maxHeartbeats 24000000
theorem conflict : allowed = [] := by decide +kernel
theorem count {m w : ℝ} (eq : w=5*m-70) (b : w ≥ 3*m-28) (d : 3*m ≤ 56) : False := by
  linarith
#print axioms conflict
#print axioms count
end Eight
