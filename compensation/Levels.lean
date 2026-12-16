import Mathlib.Data.Nat.Basic
namespace Levels

-- A_i, B_j and C_l use the forward orientation for index sums below k.
-- For A_i B_j, extensions in A, B, C, respectively.
def inA (k i j : ℕ) := if i+j < k then k else k-j
def inB (k i j : ℕ) := if i+j < k then i else k
def inC (k i j : ℕ) := if i+j < k then k-max i j else min i j

theorem crossDegree (k i j : ℕ) (hi : i < k) (hj : j < k) :
    inA k i j + inB k i j + inC k i j = 2*k - (j-i) := by
  unfold inA inB inC
  split <;> omega

-- Strict high pairs A_i B_j have i>j. For an added A_i B_j with i≤j,
-- possible common neighbours C_l lie in two disjoint integer intervals.
theorem crossIntervals (k i j l : ℕ) (h : i ≤ j) :
    (i < l ∧ l < j ∧
      ((i+j < k ∧ j+l < k ∧ l+i < k) ∨ (k ≤ i+j ∧ k ≤ j+l ∧ k ≤ l+i))) ↔
    (i+1 ≤ l ∧ l < min j (k-j)) ∨ (max (i+1) (k-i) ≤ l ∧ l < j) := by
  omega

def crossW (k i j : ℕ) :=
  (min j (k-j) - (i+1)) + (j - max (i+1) (k-i))

theorem crossCount (k i j : ℕ) (hi : i < k) (hj : j < k) (h : i ≤ j) :
    crossW k i j = min (j-i-1) (max (k-1-i-j) (i+j-k)) := by
  unfold crossW
  omega

theorem crossSmall (k i j t : ℕ) (hi : i < k) (hj : j < k) (h : i ≤ j)
    (w : crossW k i j ≤ t) :
    j ≤ i+t+1 ∨ (k ≤ i+j+t+1 ∧ i+j ≤ k+t) := by
  rw [crossCount k i j hi hj h] at w
  omega

-- A_i A_j with i≤j. Witnesses B_l, C_l, respectively.
theorem sameB (k i j l : ℕ) (h : i ≤ j) :
    (l < i ∧ l < j ∧ (i+l < k ∨ j+l < k)) ↔ l < min i (k-i) := by omega

theorem sameC (k i j l : ℕ) (h : i ≤ j) :
    (i < l ∧ j < l ∧ (k ≤ l+i ∨ k ≤ l+j)) ↔ max (j+1) (k-j) ≤ l := by omega

theorem sameCount (k i j : ℕ) (hj : j < k) :
    min i (k-i) + (k - max (j+1) (k-j)) =
    min i (k-i) + min (k-1-j) j := by omega

theorem sameSmall (k i j t : ℕ) (w : min i (k-i) + min (k-1-j) j ≤ t) :
    (i ≤ t ∨ k ≤ i+t+1) ∧ (j ≤ t ∨ k ≤ j+t+1) := by omega

theorem noCycle (k i j l m : ℕ)
    (a : i+l < k) (b : k ≤ j+l) (c : j+m < k) (d : k ≤ i+m) : False := by omega
#print axioms crossDegree
#print axioms crossIntervals
#print axioms crossSmall
#print axioms sameB
#print axioms sameC
#print axioms sameCount
#print axioms sameSmall
#print axioms noCycle
end Levels
