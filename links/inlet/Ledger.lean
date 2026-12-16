import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Inlet
set_option maxHeartbeats 1600000
noncomputable section

-- At the arc x → t, y,z ∈ I_t ∩ M_x, both in S precisely when both booleans hold.
def bit (x : Bool) : Nat := if x then 1 else 0
theorem overlap (y z face : Bool) (safe : (y && z && face) = false) :
    bit (!face) = bit (y && z) + bit (!face && !(y && z)) := by
  cases y <;> cases z <;> cases face <;> first | rfl | contradiction

-- N is the ordered mass of the missing pairs in M_x. The cost at t is N-s².
theorem localAccount (N s q : ℝ) (sub : s^2 ≤ N) :
    0 ≤ N-s^2 ∧ N-s^2 ≤ N ∧ N-s^2 ≤ N-2*q*s+q^2 := by
  exact ⟨by linarith, by linarith [sq_nonneg s], by linarith [sq_nonneg (s-q)]⟩

-- A directed pair density α in the underlying undirected graph, inside one I_t.
-- W is its complement's wedge density, H the all-blank face density.
theorem incoming (W H P P1 D α p : ℝ)
    (shadow : 5*H ≤ 3*W) (split : D = W - H - P1/3)
    (disjoint : H + P1 ≤ P) (optimal : P ≤ p)
    (jensen : (1-α)^2 ≤ W) :
    7/12-p/3 ≤ D + α := by
  linarith [sq_nonneg (α-1/6)]

-- If i > u, only u/i of the incoming inequality is needed.
theorem discount (c i u k x : ℝ)
    (hu : 0 < u) (hi : 0 ≤ i) (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hk : 0 ≤ k) (pay : k*i^3 ≤ c + i*x) :
    k*(i^2 - 4*u^2/27) ≤ c/u + x := by
  by_cases h : i ≤ u
  · have t : 0 ≤ (i-2*u/3)^2*(i+u/3) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    have f : k*(i^2-4*u^2/27)*u ≤ c+x*u := by
      linarith [mul_nonneg hk t, mul_nonneg hx (sub_nonneg.mpr h)]
    have h3 := (le_div_iff₀ hu).mpr (show (k*(i^2-4*u^2/27)-x)*u ≤ c by linarith)
    linarith
  · have h1 : k*i^2 ≤ c/u + x := by
      have h2 : 0 < i := by linarith
      have f : (k*i^2-x)*u ≤ c := by
        by_cases hz : 0 ≤ k*i^2-x
        · linarith [mul_nonneg hz (show 0 ≤ i-u by linarith)]
        · linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hz) hu.le]
      linarith [(le_div_iff₀ hu).mpr f]
    linarith [mul_nonneg hk (sq_nonneg u)]

theorem excess (q i R : ℝ) (hi : 0 ≤ i) :
    q-(R+1/50)/2 ≤ 25/4*(2*q+i-R)^2 := by
  linarith [sq_nonneg (2*q+i-R-1/25)]

theorem tailCap (q u C : ℝ) (hu : 0 < u) (hC : 0 ≤ C) (one : C ≤ 1) :
    q*C/u ≤ C + max (q-u) 0/u := by
  rw [show C + max (q-u) 0/u = (C*u + max (q-u) 0)/u by rw [add_div, mul_div_cancel_right₀ _ hu.ne']]
  apply (div_le_div_iff_of_pos_right hu).mpr
  rcases le_total q u with h|h
  · linarith [le_max_right (q-u) (0:ℝ),mul_nonneg (sub_nonneg.mpr h) hC]
  · linarith [le_max_left (q-u) (0:ℝ),mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr one)]

theorem exposure (p I u cost loss excessTail v : ℝ)
    (hp : 5/9 ≤ p) (hI : I ≤ 1)
    (base : p ≤ 5/9 + v - cost - loss)
    (paid : (7/12-p/3)*(I-4*u^2/27) ≤ cost + excessTail + loss) :
    43/108*(I-4*u^2/27) ≤ v + excessTail := by
  linarith [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 3-I+4*u^2/27 by linarith [sq_nonneg u])]

-- The second charge, separated at m=q.
theorem over (q m i L e : ℝ) (mass : q+i+m = 1)
    (l : L ≤ q^2) (a : e ≤ m^2 - 2*L + q^2) :
    9*(1-(3*q^2+m^2+3*(q*m-L)-e)-5/9) + 8*(q-i) ≤
    5*(1-(2*q+i))^2-(1-(2*q+i))-(q-i)*(1-(2*q+i))-4*(q-i)^2 := by
  rw [show m = 1-q-i by linarith] at *
  linarith

theorem under (q m i L e : ℝ) (mass : q+i+m = 1)
    (l : L ≤ q*m) (a : e ≤ 2*(q*m-L)) :
    9*(1-(3*q^2+m^2+3*(q*m-L)-e)-5/9) + 8*(q-i) ≤
    2*(1-(2*q+i))-7*(1-(2*q+i))^2+2*(q-i)*(1-(2*q+i))-4*(q-i)^2 := by
  rw [show m = 1-q-i by linarith] at *
  linarith

#print axioms overlap
#print axioms localAccount
#print axioms incoming
#print axioms discount
#print axioms excess
#print axioms tailCap
#print axioms exposure
#print axioms over
#print axioms under
end
end Inlet

namespace Inlet
def rev (i : Nat) := (3-i)%3
-- Arguments are the two directions seen from the root and the opposite status.
def source (a b : Nat) := a == 1 && b == 1
def mid (a b : Nat) := (a == 1 && b == 2) || (a == 2 && b == 1)
def mm (a b : Nat) := a == 0 && b == 0
def om (a b : Nat) := (a == 1 && b == 0) || (a == 0 && b == 1)
def ii (a b : Nat) := a == 2 && b == 2
def exactPrice (a b : Nat) : Int :=
  bit (mm a b) + 2*(bit (om a b) : Int) + bit (mid a b) - bit (ii a b)
def trans (a b c : Nat) : Nat := bit (ii a b && c != 0)
def valid (a b c : Nat) : Bool :=
  let x := rev c
  let y := rev a
  let z := rev b
  let src := source a x || source b y || source c z
  (src || exactPrice a x + exactPrice b y + exactPrice c z == 3) &&
  decide (trans a x b + trans b y c + trans c z a ≤
    (if src then bit (mid a x) + bit (mid b y) + bit (mid c z) else 0))
theorem three : ([0,1,2].all fun a => [0,1,2].all fun b =>
    [0,1,2].all fun c => valid a b c) = true := by decide +kernel

theorem floorCost (q i : ℝ) (hi : 0 ≤ i) (hm : 2*q+i ≤ 1) (hq : 7/24 ≤ q) :
    (8-27*q)*(1-2*q-i) - 4*(3*q-1)^2 ≤ 0 := by
  rcases le_total (8-27*q) 0 with a|a
  · linarith [mul_nonpos_of_nonpos_of_nonneg a (sub_nonneg.mpr hm),sq_nonneg (3*q-1)]
  · linarith [mul_nonneg a hi, mul_nonneg (sub_nonneg.mpr hq) a]

theorem base (p q i m e L C O J T : ℝ) (h : p=e+4*L+2*O-J)
    (loss : 2*O+T ≤ 2*q*i)
    (cost : C ≤ m^2-e-2*L+q^2) (cross : L ≤ q^2)
    (mass : q+i+m=1) :
    p + C + J + T ≤ 5/9 + (2*q+i-2/3)^2 + 2/3*(q-i) := by
  rw [show m = 1-q-i by linarith] at cost
  linarith

#print axioms three
#print axioms floorCost
#print axioms base
end Inlet
