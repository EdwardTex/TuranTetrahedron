import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace Prism
open Finset
set_option maxHeartbeats 1600000
noncomputable section
-- The data (a,b) represent weights on opposite sides.  An order from sources
-- to sinks is encoded recursively, with the entire opposite tail visible.
def tailMass (xs : List (ℝ × ℝ)) : ℝ × ℝ :=
  xs.foldr (fun u v => (u.1+v.1,u.2+v.2)) (0,0)
def price (l : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | p :: xs => p.1 * max ((tailMass xs).2-l) 0 +
      p.2 * max ((tailMass xs).1-l) 0 + price l xs
def legal (x : ℝ × ℝ) := 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ (x.1 = 0 ∨ x.2 = 0)
lemma shift {a b l : ℝ} (ha : 0 ≤ a) :
    max (a+b-l) 0 ≤ a + max (b-l) 0 :=
  max_le (by linarith only [le_max_left (b-l) (0:ℝ)])
    (by linarith only [le_max_right (b-l) (0:ℝ),ha])
theorem chain (l : ℝ) (hl : 0 ≤ l) (xs : List (ℝ × ℝ)) (h : ∀ p ∈ xs, legal p) :
    max ((tailMass xs).1-l) 0 * max ((tailMass xs).2-l) 0 ≤ price l xs := by
  induction xs with
  | nil =>
    simp [price,tailMass,max_eq_right (show -l ≤ 0 by linarith)]
  | cons p xs ih =>
    have h1 := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    obtain ⟨a,b⟩ := p
    obtain ⟨ha,hb,hz⟩ := h (a,b) (by simp)
    change 0 ≤ a at ha
    change 0 ≤ b at hb
    change a = 0 ∨ b = 0 at hz
    rw [price]
    change max (a + (tailMass xs).1 - l) 0 * max (b + (tailMass xs).2-l) 0 ≤
      a * max ((tailMass xs).2-l) 0 + b * max ((tailMass xs).1-l) 0 + price l xs
    rcases hz with rfl|rfl
    · simp only [zero_add,zero_mul]
      linarith only [h1,mul_le_mul_of_nonneg_left
        (shift (b:=(tailMass xs).2) (l:=l) hb) (le_max_right ((tailMass xs).1-l) (0:ℝ))]
    · simp only [zero_add,zero_mul]
      linarith only [h1,mul_le_mul_of_nonneg_right
        (shift (b:=(tailMass xs).1) (l:=l) ha) (le_max_right ((tailMass xs).2-l) (0:ℝ))]
lemma clipped {a b l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) :
    (max (a+b-l) 0)^2 + (min l (min a b))^2 ≤
      a^2+b^2 + 2 * max (a-l) 0 * max (b-l) 0 := by
  have ht : 0 ≤ min l (min a b) := le_min hl (le_min ha hb)
  rcases le_total a l with h|h
  · have k := pow_le_pow_left₀ ht ((min_le_right l (min a b)).trans (min_le_left a b)) 2
    have j := pow_le_pow_left₀ (le_max_right (a+b-l) (0:ℝ)) (max_le (by linarith : a+b-l ≤ b) hb) 2
    rw [max_eq_right (by linarith : a-l ≤ 0)]
    linarith
  rcases le_total b l with g|g
  · have k := pow_le_pow_left₀ ht ((min_le_right l (min a b)).trans (min_le_right a b)) 2
    have j := pow_le_pow_left₀ (le_max_right (a+b-l) (0:ℝ)) (max_le (by linarith : a+b-l ≤ a) ha) 2
    rw [max_eq_right (by linarith : b-l ≤ 0)]
    linarith
  rw [max_eq_left (by linarith : 0 ≤ a+b-l), max_eq_left (by linarith : 0 ≤ a-l),
    max_eq_left (by linarith : 0 ≤ b-l), min_eq_left (le_min h g)]
  linarith
theorem splitCharge {a b l p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l)
    (hp : a^2+b^2 ≤ p) (hq : max (a-l) 0 * max (b-l) 0 ≤ q) :
    (max (a+b-l) 0)^2 + (min l (min a b))^2 ≤ p+2*q := by
  linarith only [clipped ha hb hl,hp,hq]
#print axioms shift
#print axioms chain
#print axioms clipped
#print axioms splitCharge
end
end Prism
