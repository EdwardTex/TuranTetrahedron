import Std

namespace Duo
theorem sq (x : Int) : 0 ≤ x*x := by
  rcases Int.le_total 0 x with h|h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

-- A symmetric pair of oriented red edges. u,v are common-denominator
-- reciprocals of truncated degrees x,y.
theorem reciprocal (x y u v k : Int) (hx : 0 < x) (hy : 0 < y)
    (hk : 0 ≤ k) (hu : u*x=k) (hv : v*y=k) :
    k+k ≤ u*y+v*x := by
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos hx hy)
  have H := Int.mul_nonneg hk (sq (x-y))
  have A := congrArg (fun t => t*y*y) hu
  have B := congrArg (fun t => t*x*x) hv
  dsimp only at A B
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_comm,
    Int.mul_left_comm, Int.mul_assoc] at *
  omega

-- Loss at each endpoint when the degree is truncated from below.
theorem trunc (a d : Int) : d*(max (2*a) d-d) ≤ a*a := by
  rcases Int.le_total (2*a) d with h|h
  · rw [Int.max_eq_right h, Int.sub_self, Int.mul_zero]
    exact sq a
  · rw [Int.max_eq_left h]
    have H := sq (d-a)
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_comm,
      Int.mul_left_comm, Int.mul_assoc] at *
    simp only [← Int.mul_assoc] at *
    omega

-- Tangent bound at a = D / C.
theorem tangent (a D C T : Int) (h : 2*a*D ≤ T + C*a*a)
    (hC : 0 < C) (ha : C*a = D) : D*D ≤ C*T := by
  have G := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hC)
  rw [←ha] at *
  simp only [Int.mul_add, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc] at *
  simp only [←Int.mul_assoc] at *
  omega
end Duo

namespace Duo
variable {α : Type}
def S (l : List α) (f : α → Int) := (l.map f).sum

theorem mono (l : List α) {f g : α → Int} (h : ∀ i, f i ≤ g i) :
    S l f ≤ S l g := by
  induction l with
  | nil => exact Int.le_refl _
  | cons x l ih =>
    simp only [S, List.map_cons, List.sum_cons] at *
    exact Int.add_le_add (h x) ih

theorem plus (l : List α) (f g : α → Int) :
    S l (fun i => f i + g i) = S l f + S l g := by
  induction l with
  | nil => simp [S]
  | cons x l ih =>
    simp only [S, List.map_cons, List.sum_cons] at *
    omega

theorem times (l : List α) (f : α → Int) (b : Int) :
    S l (fun i => b*f i) = b*S l f := by
  induction l with
  | nil => simp [S]
  | cons x l ih =>
    simp only [S, List.map_cons, List.sum_cons, Int.mul_add] at *
    omega

theorem flip (l r : List α) (f : α → α → Int) :
    S l (fun i => S r (f i)) = S r (fun j => S l (fun i => f i j)) := by
  induction l with
  | nil =>
    suffices S r (fun _ => 0) = 0 by simp [S] at *;omega
    induction r with
    | nil => rfl
    | cons x r ih => simp [S] at *; exact ih
  | cons x l ih =>
    have eq (p : α → Int) : S (x::l) p = p x + S l p := by simp [S]
    simp only [eq,plus,ih]

def SS (l : List α) (f : α → α → Int) := S l fun i => S l (f i)
theorem SSplus (l : List α) (f g : α → α → Int) :
    SS l (fun i j => f i j + g i j) = SS l f + SS l g := by
  simp only [SS,plus]
theorem SStimes (l : List α) (f : α → α → Int) (b : Int) :
    SS l (fun i j => b*f i j) = b*SS l f := by
  simp only [SS,times]
theorem SSmono (l : List α) {f g : α → α → Int} (h : ∀ i j, f i j ≤ g i j) :
    SS l f ≤ SS l g := mono l fun i => mono l (h i)
theorem symmSum (l : List α) (f : α → α → Int) :
    SS l (fun i j => f j i) = SS l f := (flip l l f).symm

theorem lower (l : List α) (R : α → α → Int) (u x : α → Int) (k : Int)
    (hs : ∀ i j, R i j = R j i) (hR : ∀ i j, 0 ≤ R i j)
    (hx : ∀ i, 0 < x i) (hk : 0 ≤ k) (hu : ∀ i, u i*x i=k) :
    k * SS l R ≤ SS l (fun i j => R i j*(u i*x j)) := by
  let f i j := R i j*(u i*x j)
  have H : SS l (fun i j => k*R i j+k*R i j) ≤
      SS l (fun i j => f i j + f j i) := by
    apply SSmono
    intro i j
    have m := Int.mul_le_mul_of_nonneg_left
      (reciprocal _ _ _ _ _ (hx i) (hx j) hk (hu i) (hu j)) (hR i j)
    unfold f
    rw [hs j i,Int.mul_comm k]
    simpa only [Int.mul_add] using m
  rw [SSplus,SSplus,SStimes,symmSum l f] at H
  change k*SS l R ≤ SS l f
  omega
end Duo

namespace Duo
variable {α : Type}
theorem splitCost (d e u b m L : Int) (hu : 0 ≤ u) (hL : u ≤ L)
    (hm : 0 ≤ m) (he : d ≤ e) (hb : d ≤ b + m) :
    u*e ≤ L*m + u*b + L*(e-d) := by
  have A := Int.mul_le_mul_of_nonneg_left hb hu
  have B := Int.mul_le_mul_of_nonneg_right hL hm
  have C := Int.mul_le_mul_of_nonneg_right hL (by omega : 0 ≤ e-d)
  simp only [Int.mul_add,Int.mul_sub] at *
  omega

theorem budget (l : List α) (R M : α → α → Int) (u d b : α → Int) (a L : Int)
    (ha : 0 < a) (hL : 0 < L)
    (hs : ∀ i j, R i j = R j i) (hR : ∀ i j, 0 ≤ R i j)
    (hd : ∀ i, d i = S l (R i)) (hb : ∀ i, 0 ≤ b i)
    (hm : ∀ i j, 0 ≤ M i j) (hc : ∀ i j, d j ≤ b i + M i j)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ L)
    (heq : ∀ i, u i * max (2*a) (d i) = 2*a*L) :
    2*a*(SS l R - S l b) ≤ SS l (fun i j => R i j*M i j) + S l (fun _ => a*a) := by
  let x i := max (2*a) (d i)
  have hn (i) : d i ≤ x i := Int.le_max_right _ _
  have hx (i) : 0 < x i := Int.lt_of_lt_of_le (by omega : 0 < 2*a) (Int.le_max_left _ _)
  have A := lower l R u x (2*a*L) hs hR hx (Int.mul_nonneg (by omega) (by omega)) heq
  let F i j := R i j*M i j
  let B i := u i*b i
  let C i := L*(x i-d i)
  have P : SS l (fun i j => R i j*(u i*x j)) ≤
      SS l (fun i j => L*F i j + B i * R i j + C j * R j i) := by
    apply SSmono
    intro i j
    have H := Int.mul_le_mul_of_nonneg_left
      (splitCost _ _ _ _ _ _ (hu i).1 (hu i).2 (hm i j) (hn j) (hc i j)) (hR i j)
    unfold F B C
    rw [hs j i]
    simpa only [Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using H
  rw [SSplus,SSplus,SStimes, symmSum l (fun i j => C i * R i j)] at P
  have U (G : α → Int) : SS l (fun i j => G i * R i j) = S l (fun i => G i * d i) := by
    simp only [SS, times, hd]
  rw [U,U] at P
  have X : S l (fun i => B i*d i) ≤ 2*a*L*S l b := by
    rw [← times]
    apply mono
    intro i
    have H := Int.mul_le_mul_of_nonneg_right
      (Int.mul_le_mul_of_nonneg_left (hn i) (hu i).1) (hb i)
    change u i*d i*b i ≤ u i*x i*b i at H
    unfold x at H
    rw [heq] at H
    unfold B
    simpa only [Int.mul_assoc, Int.mul_comm,Int.mul_left_comm] using H
  have Y : S l (fun i => C i*d i) ≤ L*S l (fun _ => a*a) := by
    rw [← times]
    apply mono
    intro i
    unfold C x
    have H := Int.mul_le_mul_of_nonneg_left (trunc a (d i)) (Int.le_of_lt hL)
    simpa only [Int.mul_assoc, Int.mul_comm,Int.mul_left_comm] using H
  apply Int.le_of_mul_le_mul_left _ hL
  change L*(2*a*(SS l R - S l b)) ≤ L*(SS l F + S l (fun _ => a*a))
  simp only [Int.mul_add,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at A P X Y ⊢
  omega
#print axioms budget
end Duo
