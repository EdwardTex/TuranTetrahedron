import Arrows
namespace Cover
open Budget Budget.Dir Finset
noncomputable section
set_option maxHeartbeats 1500000
def f (a : Dir) := m a + 2/3*o a
def keep (a : Dir) := m a + o a
lemma corner (a b : Dir) (h : Bool)
    (free : a = out → b = out → h = false) :
    m a * o b + (2/3*o a)*m b ≤ gain a b h + f a*(keep b * ind h) := by
  cases a <;> cases b <;> cases h <;>
    simp [gain,keep,f,m,o,ind,reduceCtorEq] at * <;> norm_num
variable {V : Type} [Fintype V] (w : V → ℝ)

lemma prod (a : ℝ) (g : V → ℝ) :
    avg w (fun i => g i * a) = avg w g * a := by
  simp only [avg,sum_mul,mul_assoc]

theorem estimate (D : V → V → Dir) (H : V → V → V → Bool)
    (pos : ∀ i, 0 ≤ w i)
    (free : ∀ x y z, D x y = out → D x z = out → H x y z = false)
    (x : V) (δ : ℝ)
    (upper : avg w (fun y => f (D x y)*(avg w fun z => keep (D x z)*ind (H x y z))) ≤
      (s w D x + 2/3*q w D x)*q w D x + 2*δ) :
    2/9*(2*q w D x + s w D x - 1) ≤ row w D H x + 2/3*(q w D x-1/3) +
      (3*(q w D x-1/3)^2 + (s w D x-1/3)^2) + 2*δ := by
  have K := mono w pos (fun y => mono w pos (fun z =>
    corner (D x y) (D x z) (H x y z) (free x y z)))
  simp only [Budget.add w,scale w] at K
  rw [prod w,prod w,scale w] at K
  unfold q s at upper ⊢
  unfold row
  linarith only [K,upper,
    sq_nonneg (2*(avg w fun i => o (D x i))+(avg w fun i => m (D x i))-1),
    sq_nonneg ((avg w fun i => m (D x i))-(avg w fun i => o (D x i)))]

def extra (a : Dir) (c : Bool) := if a = inn then (0:ℝ) else ind c
def nbr (b c h : Bool) := (!b && !c && h)
lemma charge (a b : Dir) (r t h : Bool) :
    f a * (keep b * ind h) ≤ f a * ind (nbr r t h) + extra a r + extra b t := by
  cases a <;> cases b <;> cases r <;> cases t <;> cases h <;>
    simp [keep,f,m,o,ind,nbr,extra,reduceCtorEq] <;> norm_num

theorem localCover (D : V → V → Dir) (H : V → V → V → Bool)
    (pos : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (C : V → V → Bool)
    (hit : ∀ x y u v, C x y = false → C x u = false → C x v = false →
      H x y u = true → H x y v = true → H x u v = false)
    (maximal : ∀ x (U : V → Bool), (∀ u v, U u = true → U v = true → H x u v = false) →
      avg w (fun z => ind (U z)) ≤ q w D x) (x : V) :
    avg w (fun y => f (D x y)*(avg w fun z => keep (D x z)*ind (H x y z))) ≤
      (s w D x + 2/3*q w D x)*q w D x + 2*(avg w fun y => extra (D x y) (C x y)) := by
  have R (y : V) : avg w (fun z => ind (nbr (C x y) (C x z) (H x y z))) ≤ q w D x := by
    apply maximal x (fun z => nbr (C x y) (C x z) (H x y z))
    intro u v hu hv
    simp [nbr] at hu hv
    exact hit x y u v hu.1.1 hu.1.2 hv.1.2 hu.2 hv.2
  have E (y : V) := mono w pos (fun z =>
    charge (D x y) (D x z) (C x y) (C x z) (H x y z))
  simp only [Budget.add w,scale w,const w hw] at E
  have P (y : V) : 0 ≤ f (D x y) := by
    cases D x y <;> simp [f,m,o,reduceCtorEq]
    norm_num
  have I := mono w pos fun y => (E y).trans
    (add_le_add_right (add_le_add_right (mul_le_mul_of_nonneg_left (R y) (P y)) _) _)
  rw [Budget.add w, Budget.add w, prod w] at I
  simp only [f,Budget.add w,scale w,const w hw] at I ⊢
  unfold s q
  unfold q at I
  linarith only [I]

theorem globalCover (D : V → V → Dir) (H : V → V → V → Bool)
    (pos : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (sym : ∀ x y, D y x = rev (D x y)) (cyc : ∀ x y z, H x y z = H y z x)
    (free : ∀ x y z, D x y = out → D x z = out → H x y z = false)
    (C : V → V → Bool)
    (hit : ∀ x y u v, C x y = false → C x u = false → C x v = false →
      H x y u = true → H x y v = true → H x u v = false)
    (maximal : ∀ x (U : V → Bool), (∀ u v, U u = true → U v = true → H x u v = false) →
      avg w (fun z => ind (U z)) ≤ q w D x) :
    tri w (fun x y z => ind (H x y z)) ≤
    5/9 + 2*avg w (fun x => avg w fun y => extra (D x y) (C x y)) := by
  have L := mono w pos fun x =>
    estimate w D H pos free x _ (localCover w D H pos hw C hit maximal x)
  have K := compensation w D H hw pos sym cyc
  simp only [sub_eq_add_neg, Budget.add w,scale w,const w hw] at L K
  linarith only [mass w D sym hw,L,K]
theorem difference (D : V → V → Dir) (H : V → V → V → Bool)
    (pos : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (sym : ∀ x y, D y x = rev (D x y)) (cyc : ∀ x y z, H x y z = H y z x)
    (free : ∀ x y z, D x y = out → D x z = out → H x y z = false)
    (C : V → V → Bool)
    (hit : ∀ x y u v, C x y = false → C x u = false → C x v = false →
      H x y u = true → H x y v = true → H x u v = false)
    (maximal : ∀ x (U : V → Bool), (∀ u v, U u = true → U v = true → H x u v = false) →
      avg w (fun z => ind (U z)) ≤ q w D x)
    (incl : ∀ x y, D x y = inn → C x y = true)
    (A : V → V → Bool)
    (indep : ∀ x u v, A x u = true → A x v = true → H x u v = false) :
    tri w (fun x y z => ind (H x y z)) ≤
      5/9 + 2*((avg w fun x => avg w fun y => ind (C x y)) -
        (avg w fun x => avg w fun y => ind (A x y))) := by
  have X (x y : V) : ind (C x y) = extra (D x y) (C x y) + o (D y x) := by
    rw [sym x y]
    cases h : D x y <;> simp [extra,o,rev,reduceCtorEq]
    rw [incl x y h]
    rfl
  have E : (avg w fun x => avg w fun y => ind (C x y)) =
      (avg w fun x => avg w fun y => extra (D x y) (C x y)) + avg w (q w D) := by
    simp_rw [X]
    simp only [Budget.add w]
    rw [swap w (fun x y => o (D y x))]
    rfl
  have K := mono w pos (fun x => maximal x (A x) (indep x))
  have G := globalCover w D H pos hw sym cyc free C hit maximal
  linarith only [G,K,E]
#print axioms globalCover
#print axioms difference
end
end Cover
