import Std
namespace Gap
/-- Ordered colours of clones, under the standard cyclic three-part construction. -/
def paint (i j : Fin 3) : Bool :=
  (i == 2 && j == 2) || (i == 1 && j != 1) || (i != 1 && j == 1)
def face (a b c : Fin 3) : Bool :=
  (a != b && b != c && c != a) ||
  (a == b && a+1 == c) || (b == c && b+1 == a) || (a == c && c+1 == b)
theorem both : ∀ a b c, face a b c = true →
    ¬(paint a b = paint a c ∧ paint a b = paint b c) := by decide
theorem noFour : ∀ a b c d, face a b c = true → face a b d = true →
   face a c d = true → face b c d = true → False := by decide
theorem no31 (a b c : Fin 3) (hit : Bool → Prop)
    (disjoint : ¬ (hit true ∧ hit false)) (f : face a b c = true)
    (h₁ : hit (paint a b)) (h₂ : hit (paint a c)) (h₃ : hit (paint b c)) : False := by
  have ex := both a b c f
  generalize paint a b = x at *
  generalize paint a c = y at *
  generalize paint b c = z at *
  cases x <;> cases y <;> cases z <;> simp_all
/-- If windows of lengths 7 and 7 are placed in an n-cycle, no mutual selection. -/
theorem no22 (n d : Nat) (h : 29 ≤ n) (a : 1 ≤ d) (b : d ≤ 14) :
    14 < n-d := by omega
/-- Taking expectations of the integral certificate on an eight-point sample.
The three inputs use the same scaling as the certificate. -/
theorem allocation (a b c used kept : Int)
    (h : a ≥ used + kept) (k : 42*kept ≥ b) (u : 168*used ≥ 53*c) :
    168*a ≥ 4*b+53*c := by omega

theorem support (n : Nat) (h : n ≤ 63) :
    72*n*n*3 < 553*1560 := by
  have hle := Nat.mul_le_mul h h
  rw [Nat.mul_assoc 72 n n]
  omega

/-- Polynomials after multiplying B and C by 8 and 36 respectively. -/
def b8 (n : Int) := 4*n-167
def c36 (n : Int) := 20*(n-1)*(n-2)-18*(n-2)+477
theorem coef (n : Int) (hn : 29 ≤ n) :
    0 < c36 n ∧ 0 < 9*n*b8 n+4*c36 n := by
  have h := Int.mul_nonneg (show 0 ≤ n-29 by omega) (show 0 ≤ n-29 by omega)
  unfold c36 b8
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,Int.mul_comm,
    Int.mul_left_comm,Int.mul_assoc] at *
  simp only [← Int.mul_assoc] at *
  omega
theorem eqCase (n : Int) :
    477*n*n + 9*n*b8 n + 2*c36 n = 553*(n-1)*(n-2) := by
  unfold c36 b8
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,Int.mul_comm,
    Int.mul_left_comm,Int.mul_assoc]
  simp only [← Int.mul_assoc]
  omega
#print axioms no31
#print axioms noFour
#print axioms coef
#print axioms eqCase
#print axioms support


-- Graphs with three or more exceptional deletions are treated separately. For any given triple
-- in the other cases, at least four of the six available parents are strong.
theorem average (k : Nat) (hk : k ≤ 2) :
    6*2425 ≤ (6-k)*2452+k*2375 := by omega

def c180 (n : Int) := 100*(n-1)*(n-2)-90*(n-2)+2439
def b40 (n : Int) := 20*(n-2)-813

theorem coefNine (n : Int) (hn : 33 ≤ n) :
   0 < c180 n ∧ 0 < 9*n*b40 n+4*c180 n := by
  have h := Int.mul_nonneg (show 0 ≤ n-33 by omega) (show 0 ≤ n-33 by omega)
  unfold c180 b40
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,Int.mul_comm,
    Int.mul_left_comm,Int.mul_assoc] at *
  simp only [← Int.mul_assoc] at *
  omega

theorem eqNine (n : Int) :
    2439*n*n + 9*n*b40 n + 2*c180 n = 2819*(n-1)*(n-2) := by
  unfold c180 b40
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,Int.mul_comm,
    Int.mul_left_comm,Int.mul_assoc]
  simp only [← Int.mul_assoc]
  omega

theorem supportNine (n : Nat) (h : n ≤ 64) :
    360*n*n*(9*301237472486587007-5*540371501481299682)
        < 2819*9*540371501481299682 := by
  have hle := Nat.mul_le_mul h h
  rw [Nat.mul_assoc 360 n n]
  omega

#print axioms average
#print axioms coefNine
#print axioms eqNine
#print axioms supportNine
end Gap
