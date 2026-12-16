import Mathlib.Tactic.Ring

/-!
Packed integer comparisons, independently of the Turán argument.

A lane of x contains lo-1, a lane of y contains hi-lo-1.
The one-bit guard on the residual and the 128-bit guards on x,y
ensure that the packed equality cannot conceal carries between rows.
-/
namespace ExactPrice

def base : ℕ := 2^256
def lane (x i : ℕ) := x / base^i % base

def ones (n : ℕ) : ℕ := ((1 <<< (256*n)) - 1) / (base - 1)

theorem ones_spec (n : ℕ) : (base - 1) * ones n + 1 = base^n := by
  have b : 1 < base := by decide
  have aux : ∃ t, (base - 1) * t + 1 = base^n := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨base*t+1, ?_⟩
      rw [pow_succ, ← ht, Nat.mul_add, Nat.mul_one]
      rw [Nat.add_assoc, Nat.sub_add_cancel (by omega)]
      ring
  obtain ⟨t, ht⟩ := aux
  have ho : ones n = t := by
    unfold ones
    rw [Nat.shiftLeft_eq, Nat.one_mul, pow_mul]
    change (base^n - 1) / (base-1) = t
    rw [← ht, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega)]
  rw [ho, ht]

theorem ones_succ (n : ℕ) : ones (n+1) = base * ones n + 1 := by
  have b : 1 < base := by decide
  apply Nat.eq_of_mul_eq_mul_left (show 0 < base-1 by omega)
  apply Nat.add_right_cancel (m := 1)
  rw [ones_spec, pow_succ, ← ones_spec n, Nat.mul_add (base-1), Nat.mul_one]
  rw [Nat.add_assoc ((base-1) * (base * ones n)), Nat.sub_add_cancel (by omega)]
  ring

theorem and_mod (x z : ℕ) : (x &&& z) % base = x % base &&& z % base := by
  unfold base
  rw [← Nat.and_two_pow_sub_one_eq_mod, ← Nat.and_two_pow_sub_one_eq_mod,
    ← Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.and_assoc]
  rw [← Nat.and_assoc (2^256-1) z, Nat.and_comm (2^256-1) z, Nat.and_assoc, Nat.and_self]

theorem and_div (x z : ℕ) : (x &&& z) / base = x / base &&& z / base := by
  unfold base
  rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]

def fits (n w x : ℕ) : Prop := x &&& (ones n * (w-1)) = x

theorem peel {n w x : ℕ} (hw : 0 < w) (hw' : w ≤ base)
    (h : fits (n+1) w x) : x % base < w ∧ fits n w (x/base) := by
  have b : 0 < base := by decide
  have hlt : w-1 < base := by omega
  unfold fits at *
  rw [ones_succ, Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at h
  have m := congrArg (fun u => u % base) h
  have d := congrArg (fun u => u / base) h
  dsimp only at m d
  rw [and_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt] at m
  rw [and_div, Nat.mul_add_div b, Nat.div_eq_of_lt hlt, Nat.add_zero] at d
  refine ⟨?_, d⟩
  have l : x % base ≤ w-1 := by
    conv => lhs; rw [← m]
    exact Nat.and_le_right
  omega

private theorem addlane {x a z : ℕ} (_h : a * (x%base + 1) + z%base < base) (t : ℕ) :
    a * (x + (base*t+1)) + z =
    base * (a * (x/base + t) + z/base) + (a * (x%base + 1) + z%base) := by
  calc
    _ = a * ((base*(x/base)+x%base) + (base*t+1)) + (base*(z/base)+z%base) := by
        rw [Nat.div_add_mod, Nat.div_add_mod]
    _ = _ := by ring

theorem lanes {a b : ℕ} (ha : a < 2^124) (hb : b < 2^124)
    {n x y e : ℕ} (hx : fits n (2^128) x) (hy : fits n (2^128) y)
    (he : fits n (2^255) e)
    (eq : b * (x + ones n) = a * (y + ones n) + e) (i : ℕ) (hi : i < n) :
    a * (lane y i + 1) ≤ b * (lane x i + 1) := by
  induction n generalizing x y e i with
  | zero => omega
  | succ n ih =>
    obtain ⟨xl,xd⟩ := peel (by decide) (by decide) hx
    obtain ⟨yl,yd⟩ := peel (by decide) (by decide) hy
    obtain ⟨el,ed⟩ := peel (by decide) (by decide) he
    have small : ∀ k u : ℕ, k < 2^124 → u < 2^128 → k * (u+1) ≤ 2^252 := by
      intro k u hk hu
      change k * (u+1) ≤ 2^124 * 2^128
      exact Nat.mul_le_mul (Nat.le_of_lt hk) (show u+1 ≤ 2^128 by omega)
    have l : b * (x%base + 1) + 0 % base < base := by
      have := small b _ hb xl
      rw [Nat.zero_mod, Nat.add_zero]
      change _ < 2^256
      omega
    have r : a * (y%base + 1) + e % base < base := by
      have := small a _ ha yl
      change _ < 2^256
      omega
    rw [ones_succ] at eq
    have eq' := eq
    conv at eq' => lhs; rw [← Nat.add_zero (b * _), addlane l (ones n)]
    rw [addlane r (ones n)] at eq'
    cases i with
    | zero =>
      have h := congrArg (fun u => u % base) eq'
      dsimp only at h
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt l, Nat.mod_eq_of_lt r] at h
      rw [Nat.zero_mod, Nat.add_zero] at h
      simp only [lane, pow_zero, Nat.div_one]
      omega
    | succ i =>
      have h := congrArg (fun u => u / base) eq'
      dsimp only at h
      have hp : 0 < base := by decide
      rw [Nat.mul_add_div hp, Nat.mul_add_div hp, Nat.div_eq_of_lt l, Nat.div_eq_of_lt r] at h
      simp only [Nat.zero_div, Nat.add_zero] at h
      have recH := ih xd yd ed h i (by omega)
      simpa only [lane, pow_succ', Nat.div_div_eq_div_mul] using recH
end ExactPrice
