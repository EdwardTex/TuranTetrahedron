import Transfer

/-! Independent labelled positions. A representation is a finite conic
combination of Transfer.Term evaluations, even away from optimal weights. -/
noncomputable section
open scoped BigOperators
namespace Tide
variable {V : Type} [Fintype V] {H : Kernel V} {w : V → ℝ}
def Represents (H : Kernel V) (w : V → ℝ) (z : ℝ) : Prop :=
  ∃ (n : ℕ) (t : Fin n → Term V) (c : Fin n → ℝ),
    (∀ i, 0 ≤ c i) ∧ z = ∑ i, c i * Term.eval H w (t i)

theorem Represents.family {I : Type} [Fintype I] (t : I → Term V) (c : I → ℝ)
    (hc : ∀ i, 0 ≤ c i) : Represents H w (∑ i, c i * Term.eval H w (t i)) := by
  let e := (Fintype.equivFin I).symm
  exact ⟨_, t ∘ e, c ∘ e, fun i => hc (e i),
    (e.sum_comp (fun i => c i * Term.eval H w (t i))).symm⟩

theorem Represents.single (t : Term V) : Represents H w (Term.eval H w t) := by
  simpa using Represents.family (H:=H) (w:=w) (fun _ : Unit => t)
    (fun _ => 1) (fun _ => zero_le_one)

theorem Represents.zero : Represents H w 0 :=
  ⟨0, Fin.elim0, Fin.elim0,  (fun i => Fin.elim0 i), by simp⟩

theorem Represents.scale {x : ℝ} (h : Represents H w x) {a : ℝ} (ha : 0 ≤ a) :
    Represents H w (a*x) := by
  obtain ⟨n,t,c,hc,rfl⟩ := h
  exact ⟨n,t,fun i => a*c i, fun i => mul_nonneg ha (hc i), by
    simp only [Finset.mul_sum, mul_assoc]⟩

theorem Represents.add {x y : ℝ} (hx : Represents H w x) (hy : Represents H w y) :
    Represents H w (x+y) := by
  obtain ⟨n,t,c,hc,rfl⟩ := hx
  obtain ⟨m,u,d,hd,rfl⟩ := hy
  have h := Represents.family (H:=H) (w:=w) (Sum.elim t u) (Sum.elim c d)
    (by rintro (i|i); exact hc i; exact hd i)
  simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using h

theorem Represents.sum {I : Type} [Fintype I] {f : I → ℝ}
    (hf : ∀ i, Represents H w (f i)) : Represents H w (∑ i, f i) := by
  choose n t c hc h using hf
  have h' := Represents.family (H:=H) (w:=w)
    (fun i : Σ i, Fin (n i) => t i.1 i.2) (fun i => c i.1 i.2) (fun i => hc i.1 i.2)
  simpa only [Fintype.sum_sigma,h] using h'

abbrev Draw (n : ℕ) (V : Type) := Fin n → V
def wt {n : ℕ} (w : V → ℝ) (x : Draw n V) := ∏ i, w (x i)
def avg {n : ℕ} (w : V → ℝ) (f : Draw n V → ℝ) := ∑ x, wt w x * f x
variable {k r : ℕ}
theorem Represents.avg {f : Draw k V → ℝ} (hw : w ∈ stdSimplex ℝ V)
    (hf : ∀ x, Represents H w (f x)) : Represents H w (Tide.avg w f) :=
  Represents.sum fun x => (hf x).scale (Finset.prod_nonneg fun _ _ => hw.1 _)

theorem avg_const (hw : w ∈ stdSimplex ℝ V) (c : ℝ) :
    avg w (fun _ : Draw k V => c) = c := by
  simp only [avg, wt, ← Finset.sum_mul, ← Fintype.sum_pow, hw.2, one_pow, one_mul]

theorem avg_add (f g : Draw k V → ℝ) :
    avg w (fun x => f x + g x) = avg w f + avg w g := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

theorem avg_sub (f g : Draw k V → ℝ) :
    avg w (fun x => f x - g x) = avg w f - avg w g := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

theorem avg_scale (a : ℝ) (f : Draw k V → ℝ) :
    avg w (fun x => a * f x) = a * avg w f := by
  simp only [avg, Finset.mul_sum, mul_left_comm a]

theorem avg_sum {I : Type} [Fintype I] (f : I → Draw k V → ℝ) :
    avg w (fun x => ∑ i, f i x) = ∑ i, avg w (f i) := by
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem avg_perm (p : Equiv.Perm (Fin k)) (f : Draw k V → ℝ) :
    avg w (fun x => f (x ∘ p)) = avg w f := by
  let e := Equiv.arrowCongr p.symm (Equiv.refl V)
  unfold avg
  refine Eq.trans ?_ (e.sum_comp (fun x => wt w x * f x))
  refine Finset.sum_congr rfl fun x _ => ?_
  exact congrArg (· * f (x ∘ p)) (Equiv.prod_comp p (fun i => w (x i))).symm

theorem avg_split (r k : ℕ) (f : Draw (r+k) V → ℝ) :
    avg w f = avg w (fun x : Draw r V => avg w (fun y : Draw k V => f (Fin.append x y))) := by
  unfold avg
  rw [← (Fin.appendEquiv (α:=V) r k).sum_comp (fun x => wt w x * f x), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  change (∏ i, w (Fin.append x y i)) * f (Fin.append x y) = _
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, wt, mul_assoc]

theorem avg_three (f : Draw 3 V → ℝ) :
    avg w f = ∑ i, ∑ j, ∑ l, w i * w j * w l * f ![i,j,l] := by
  let e : V × V × V ≃ Draw 3 V :=
    { toFun := fun p => ![p.1,p.2.1,p.2.2]
      invFun := fun x => (x 0,x 1,x 2)
      left_inv := by intro p; rfl
      right_inv := by intro x; ext i; fin_cases i <;> rfl }
  unfold avg
  rw [← e.sum_comp (fun x => wt w x * f x)]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  simp [e,wt,Fin.prod_univ_succ,mul_assoc]

theorem avg_product (f : Draw k V → ℝ) :
    avg w (fun x : Draw k V => avg w (fun y : Draw k V => f x * f y)) = (avg w f)^2 := by
  simp only [avg_scale]
  simp only [avg,pow_two,Finset.sum_mul,mul_assoc]

theorem rep_square (hw : w ∈ stdSimplex ℝ V) (x : ℝ) : Represents H w (x^2) := by
  have h := Represents.single (H:=H) (w:=w) (Term.gram fun _ => x)
  simpa only [Term.eval, ← Finset.sum_mul, ← Finset.mul_sum, hw.2, mul_one, one_mul,
    pow_two] using h
end Tide
