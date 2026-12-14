import Std

/- Finite algebra only, with all quantities scaled to integers.
A row includes its multiplicity. c, a, b correspond to h*C, A, B
after clearing denominators and scaling the density unit. -/
namespace WeightedStationarity
structure Row where
  h : Int
  c : Int
  a : Int
  b : Int

def total (f : Row → Int) : List Row → Int
  | [] => 0
  | r :: rs => f r + total f rs

theorem combine (u : Int) (rs : List Row)
    (rows : ∀ r ∈ rs, r.c + r.a ≤ u * (r.h + r.b)) :
    total Row.c rs + total Row.a rs ≤ u * (total Row.h rs + total Row.b rs) := by
  induction rs with
  | nil => simp [total]
  | cons r rs ih =>
    have h := rows r (by simp)
    have h' := ih (fun t ht => rows t (by simp [ht]))
    simp only [total, Int.mul_add] at h h' ⊢
    omega

theorem upper (p u e d : Int) (rs : List Row)
    (rows : ∀ r ∈ rs, r.c + r.a ≤ u * (r.h + r.b))
    (squares : p * total Row.h rs ≤ total Row.c rs + e)
    (regular : p * total Row.b rs ≤ total Row.a rs + d) :
    (p-u) * (total Row.h rs + total Row.b rs) ≤ e+d := by
  have h := combine u rs rows
  rw [Int.sub_mul, Int.mul_add p]
  omega

theorem exact (p u : Int) (rs : List Row)
    (rows : ∀ r ∈ rs, r.c + r.a ≤ u * (r.h + r.b))
    (squares : p * total Row.h rs ≤ total Row.c rs)
    (regular : p * total Row.b rs = total Row.a rs)
    (positive : 0 < total Row.h rs + total Row.b rs) : p ≤ u := by
  have h := upper p u 0 0 rs rows (by simpa using squares) (by omega)
  apply Classical.byContradiction
  intro hpu
  have hp : 0 < p-u := by omega
  have := Int.mul_pos hp positive
  omega

#print axioms upper
#print axioms exact
end WeightedStationarity
