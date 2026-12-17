import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Analytic and aggregation lemmas for the seven-position bound.
The finite row certificate and its interpretation are explicit hypotheses.
-/
noncomputable section
open Filter Topology
namespace Nexus
def U : ℝ := 1696993816498817181 / 3044378177566763915

theorem compare : (5:ℝ)/9 < U ∧ U < 557418861101/10^12 ∧
    U < 6053530130996449121662107919173531119/10859130661642128402938056554572409752 := by
  unfold U
  norm_num

/-- Clear the denominator after multiplying a positive vertex weight by
    1+t*g. Here m is the mean of g and a,b,c are the three mixed moments. -/
def residual (q m a b c t : ℝ) :=
  (q + 3*t*a + 3*t^2*b + t^3*c) - q*(1+t*m)^3
theorem variation (q m a b c : ℝ)
    (maximal : ∀ᶠ t : ℝ in 𝓝 0, residual q m a b c t ≤ 0) :
    a = q*m ∧ b ≤ q*m^2 := by
  have h : IsLocalMax (residual q m a b c) 0 := by
    filter_upwards [maximal] with t ht
    simpa [residual] using ht
  have hd : HasDerivAt (residual q m a b c) (3*a-3*q*m) 0 := by
    have X := hasDerivAt_id' (0:ℝ)
    have Y := (((hasDerivAt_const (0:ℝ) q).add ((X.const_mul 3).mul_const a)).add
      (((X.mul X).const_mul 3).mul_const b)).add (((X.mul X).mul X).mul_const c)
    have G := (X.mul_const m).const_add 1
    have Z := ((G.mul G).mul G).const_mul q
    convert Y.sub Z using 1
    · funext t
      simp [residual, pow_succ]
    · ring
  have ha := h.hasDerivAt_eq_zero hd
  refine ⟨by linarith, ?_⟩
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, b ≤ q*m^2 := by
    have hpos := maximal.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    have hn0 : Tendsto (fun x : ℝ => -x) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)) (a := 0))).neg
    have hneg := hn0.eventually maximal
    filter_upwards [hpos,hneg,self_mem_nhdsWithin] with t hp hn hgt
    have ht0 : 0 < t := hgt
    unfold residual at hp hn
    apply le_of_mul_le_mul_left _ (show 0 < 6*t^2 by positivity)
    linarith only [hp,hn]
  exact ht.exists.choose_spec

theorem square {ι : Type} [Fintype ι] (w f : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, w i * w j * (f i * f j) := by
  have eq : (∑ i, ∑ j, w i * w j * (f i * f j)) = (∑ i, w i*f i)^2 := by
    rw [pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [eq]
  exact sq_nonneg _

variable {V : Type} [Fintype V]
abbrev Kernel (V : Type) := V → V → V → ℝ
def mass (w : V → ℝ) := ∑ i, w i
def energy (H : Kernel V) (w : V → ℝ) :=
  ∑ i, ∑ j, ∑ k, H i j k * w i * w j * w k
def first (H : Kernel V) (w f : V → ℝ) :=
  ∑ i, ∑ j, ∑ k, H i j k * w i * w j * w k * ((f i + f j + f k)/3)
def second (H : Kernel V) (w f : V → ℝ) :=
  ∑ i, ∑ j, ∑ k, H i j k * w i * w j * w k * ((f i*f j + f i*f k + f j*f k)/3)
def tilt (w f : V → ℝ) (t : ℝ) := fun i => w i * (1+t*f i)

theorem expansion (H : Kernel V) (w f : V → ℝ) (t : ℝ) :
    energy H (tilt w f t) = energy H w + 3*t*first H w f +
      3*t^2*second H w f + t^3*energy H (w*f) := by
  simp only [energy, tilt, first, second, Pi.mul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  ring

def Opt (H : Kernel V) (w : V → ℝ) : Prop :=
  w ∈ stdSimplex ℝ V ∧ ∀ v ∈ stdSimplex ℝ V, energy H v ≤ energy H w

theorem exists_opt (H : Kernel V) (u : V → ℝ) (hu : u ∈ stdSimplex ℝ V) :
    ∃ w, Opt H w := by
  have h : Continuous (energy H) := by unfold energy; fun_prop
  obtain ⟨w,hw,hmax⟩ := (isCompact_stdSimplex V).exists_isMaxOn ⟨u,hu⟩ h.continuousOn
  exact ⟨w,hw,fun _ hv => hmax hv⟩

theorem homogeneous {H : Kernel V} {w : V → ℝ} (ho : Opt H w)
    (v : V → ℝ) (hv : ∀ i, 0 ≤ v i) :
    energy H v ≤ energy H w * mass v ^ 3 := by
  have hz : 0 ≤ mass v := Finset.sum_nonneg (fun i _ => hv i)
  rcases eq_or_lt_of_le hz with h|h
  · have hv0 : ∀ i, v i = 0 :=
      fun i => (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := v)
        (fun j _ => hv j)).mp h.symm i (Finset.mem_univ i)
    simp [← h,energy,hv0]
  let y := fun i => v i / mass v
  have hy : y ∈ stdSimplex ℝ V := by
    refine ⟨fun i => div_nonneg (hv i) h.le, ?_⟩
    simp only [y, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ h.ne'
  have e : energy H y = energy H v / mass v ^ 3 := by
    simp only [energy, y, div_eq_mul_inv, Finset.sum_mul, inv_pow]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    ring
  exact (div_le_iff₀ (pow_pos h 3)).mp (e ▸ ho.2 y hy)

theorem optimal_moments {H : Kernel V} {w : V → ℝ} (ho : Opt H w) (f : V → ℝ) :
    first H w f = energy H w * mass (w*f) ∧
    second H w f ≤ energy H w * mass (w*f)^2 := by
  apply variation _ _ _ _ (energy H (w*f))
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < 1+t*f i := by
    rw [Filter.eventually_all]
    intro i
    have c : Continuous (fun t : ℝ => 1+t*f i) := by fun_prop
    exact c.continuousAt.eventually (lt_mem_nhds (by simp : (0:ℝ) < 1+0*f i))
  filter_upwards [he] with t ht
  have hm : mass (tilt w f t) = 1+t*mass (w*f) := by
    simp only [mass, tilt, mul_add, mul_one, Pi.mul_apply, Finset.sum_add_distrib, ho.1.2,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have h := homogeneous ho (tilt w f t) (fun i => mul_nonneg (ho.1.1 i) (ht i).le)
  rw [hm,expansion] at h
  exact sub_nonpos.mpr h

/-- A named scalar term of the variational certificate. The first and
    second moments are symmetrized, so no symmetry assumption is needed. -/
inductive Term (V : Type) where
  | linear (f : V → ℝ) (signed : ℝ)
  | curvature (f : V → ℝ)
  | selector (f : V → ℝ) (hf : ∀ i, 0 ≤ f i)
  | gram (f : V → ℝ)
def Term.eval (H : Kernel V) (w : V → ℝ) : Term V → ℝ
  | .linear f a => a*(first H w f - energy H w * mass (w*f))
  | .curvature f => energy H w * mass (w*f)^2 - second H w f
  | .selector f _ => energy H w * mass (w*f)^3 - energy H (w*f)
  | .gram f => ∑ i, ∑ j, w i * w j * (f i * f j)

theorem term_nonneg {H : Kernel V} {w : V → ℝ} (ho : Opt H w)
    (t : Term V) : 0 ≤ Term.eval H w t := by
  cases t with
  | linear f a => simp [Term.eval,(optimal_moments ho f).1]
  | curvature f => exact sub_nonneg.mpr (optimal_moments ho f).2
  | selector f hf => exact sub_nonneg.mpr (homogeneous ho (w*f)
      (fun i => mul_nonneg (ho.1.1 i) (hf i)))
  | gram f => exact square w f

structure Row where
  lo : ℤ
  hi : ℤ

def Row.num (r : Row) : ℝ := 557418945*r.hi - 1000000000*r.lo
def Row.den (r : Row) : ℝ := 1000000000*((r.hi:ℝ)-r.lo)
def Accepted (r : Row) : Prop :=
  0 < r.lo ∧ r.lo < r.hi ∧
  (557418945*r.hi - 1000000000*r.lo)*3044378177566763915 ≤
  1000000000*(r.hi-r.lo)*1696993816498817181

theorem affine (r : Row) (q : ℝ) :
    r.num - q*r.den = -((1-q)*1000000000*r.lo +
      (1000000000*q-557418945)*r.hi) := by
  unfold Row.num Row.den
  ring

theorem price_of_int (r : Row) (h : Accepted r) :
    0 < r.den ∧ r.num ≤ U*r.den := by
  obtain ⟨_,hlt,cmp⟩ := h
  have hm : (r.lo:ℝ) < r.hi := by exact_mod_cast hlt
  have k : r.num*3044378177566763915 ≤ r.den*1696993816498817181 := by
    unfold Row.num Row.den
    exact_mod_cast cmp
  constructor
  · unfold Row.den
    linarith
  · unfold U
    linarith only [k]

/-- The interface to the finite computation. The identity is a separate
    obligation from the row inequalities and the positivity of denominators. -/
structure Certificate (H : Kernel V) (w : V → ℝ) where
  rows : ℕ
  terms : ℕ
  r : Fin rows → Row
  μ : Fin rows → ℝ
  μpos : ∀ i, 0 ≤ μ i
  normalization : ∑ i, μ i = 1
  positive : ∀ i, 0 < (r i).den
  price : ∀ i, (r i).num ≤ U * (r i).den
  t : Fin terms → Term V
  c : Fin terms → ℝ
  cpos : ∀ i, 0 ≤ c i
  identity : (∑ i, μ i * ((r i).num - energy H w * (r i).den)) =
    ∑ j, c j * Term.eval H w (t j)

theorem combine {H : Kernel V} {w : V → ℝ} (ho : Opt H w)
    (z : Certificate H w) : energy H w ≤ U := by
  by_contra! h
  have ha : 0 ≤ ∑ i, z.μ i * ((z.r i).num - energy H w * (z.r i).den) := by
    rw [z.identity]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (z.cpos j) (term_nonneg ho _)
  have hg : ∀ i, (z.r i).num - energy H w * (z.r i).den < 0 :=
    fun i => sub_neg.mpr (lt_of_le_of_lt (z.price i)
      (mul_lt_mul_of_pos_right h (z.positive i)))
  have hz : ∃ i, 0 < z.μ i := by
    by_contra! hh
    have zero := Finset.sum_nonpos (s := Finset.univ) (fun i _ => hh i)
    rw [z.normalization] at zero
    exact (not_le.mpr zero_lt_one) zero
  obtain ⟨i, hi⟩ := hz
  exact not_lt.mpr ha (Finset.sum_neg'
    (fun j _ => mul_nonpos_of_nonneg_of_nonpos (z.μpos j) (hg j).le)
    ⟨i,Finset.mem_univ i,mul_neg_of_pos_of_neg hi (hg i)⟩)

def Certified (H : Kernel V) := ∀ w, Opt H w → Nonempty (Certificate H w)

theorem weighted {H : Kernel V} (h : Certified H) (u : V → ℝ)
    (hu : u ∈ stdSimplex ℝ V) : energy H u ≤ U := by
  obtain ⟨w,ho⟩ := exists_opt H u hu
  obtain ⟨z⟩ := h w ho
  exact (ho.2 u hu).trans (combine ho z)

def uniform (n : ℕ) : Fin n → ℝ := fun _ => (n:ℝ)⁻¹
theorem asymptotic (H : ∀ n : ℕ, Kernel (Fin n)) (d : ℕ → ℝ) (π : ℝ)
    (ok : ∀ᶠ n in atTop, Certified (H n))
    (count : ∀ᶠ n in atTop, energy (H n) (uniform n) =
      d n * (1-(n:ℝ)⁻¹) * (1-2*(n:ℝ)⁻¹))
    (hd : Tendsto d atTop (𝓝 π)) : π ≤ U := by
  have inv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have lim : Tendsto (fun n => d n * (1-(n:ℝ)⁻¹) * (1-2*(n:ℝ)⁻¹))
      atTop (𝓝 π) := by
    simpa using ((hd.mul (tendsto_const_nhds (x := (1:ℝ)) |>.sub inv)).mul
      (tendsto_const_nhds (x := (1:ℝ)) |>.sub (inv.const_mul 2)))
  apply le_of_tendsto lim
  filter_upwards [ok,count,eventually_gt_atTop (0:ℕ)] with n hn he hp
  rw [← he]
  apply weighted hn
  refine ⟨fun i => by unfold uniform; positivity, ?_⟩
  simp [uniform, ne_of_gt hp]

#print axioms variation
#print axioms optimal_moments
#print axioms weighted
#print axioms asymptotic
end Nexus

namespace Nexus
/-- Ordered distinct vertex triples. When H is the adjacency tensor of a
    simple three-graph this counts each edge six times. -/
def density {n : ℕ} (H : Kernel (Fin n)) :=
  (∑ i, ∑ j, ∑ k, H i j k) / ((n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2))

theorem sampling {n : ℕ} (hn : 2 < n) (H : Kernel (Fin n)) :
    energy H (uniform n) = density H * (1-(n:ℝ)⁻¹) * (1-2*(n:ℝ)⁻¹) := by
  have h0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have h2 : (2:ℝ) < n := by exact_mod_cast hn
  have t1 := (sub_pos.mpr h1).ne'
  have t2 := (sub_pos.mpr h2).ne'
  simp only [energy, uniform, density, ← Finset.sum_mul]
  field_simp
  ring

theorem density_bound (H : ∀ n : ℕ, Kernel (Fin n)) (π : ℝ)
    (ok : ∀ᶠ n in atTop, Certified (H n))
    (hd : Tendsto (fun n => density (H n)) atTop (𝓝 π)) : π ≤ U := by
  refine asymptotic H _ π ok ?_ hd
  filter_upwards [eventually_gt_atTop (2:ℕ)] with n hn
  exact sampling hn (H n)
#print axioms density_bound
end Nexus

namespace Nexus
/-- A simple tetrahedron-free 3-uniform hypergraph. The four positions in
    noK need not be distinct. This is equivalent to the distinct version
    because triples with a repeated vertex have value zero. -/
structure Free {V : Type} (H : Kernel V) : Prop where
  bit : ∀ i j k, H i j k = 0 ∨ H i j k = 1
  repeatZero : ∀ i j, H i i j = 0
  rotate : ∀ i j k, H i j k = H j k i
  swap : ∀ i j k, H i j k = H j i k
  noK : ∀ i j k l, H i j k * H i j l * H i k l * H j k l = 0

def sample {V W : Type} (H : Kernel V) (x : W → V) : Kernel W :=
  fun i j k => H (x i) (x j) (x k)

theorem pullback {V W : Type} {H : Kernel V} (h : Free H) (x : W → V) :
    Free (sample H x) where
  bit _ _ _ := h.bit _ _ _
  repeatZero _ _ := h.repeatZero _ _
  rotate _ _ _ := h.rotate _ _ _
  swap _ _ _ := h.swap _ _ _
  noK _ _ _ _ := h.noK _ _ _ _

abbrev Seven := Kernel (Fin 7)
def iid {V : Type} (w : V → ℝ) (x : Fin 7 → V) := ∏ i, w (x i)
theorem normalized {V : Type} [Fintype V] (w : V → ℝ) (h : w ∈ stdSimplex ℝ V) :
    ∑ x : Fin 7 → V, iid w x = 1 := by
  unfold iid
  rw [← Fintype.sum_pow, h.2, one_pow]

/-- Two obligations on the same table, defined on seven labelled positions.
    The finite row prices and the expectation identity are separated. -/
def Priced (R : Seven → Row) : Prop :=
  ∀ G, Free G → Accepted (R G)

structure Expansion (R : Seven → Row) {V : Type} [Fintype V]
    (H : Kernel V) (w : V → ℝ) where
  terms : ℕ
  t : Fin terms → Term V
  c : Fin terms → ℝ
  cpos : ∀ i, 0 ≤ c i
  identity : (∑ x : Fin 7 → V, iid w x *
    ((R (sample H x)).num - energy H w * (R (sample H x)).den)) =
      ∑ j, c j * Term.eval H w (t j)

/-- The decomposition is required throughout the simplex, including
    distributions with zero weights. No extremality is assumed here. -/
def Decomposes (R : Seven → Row) : Prop :=
  ∀ n (H : Kernel (Fin n)), Free H → ∀ w ∈ stdSimplex ℝ (Fin n),
    Nonempty (Expansion R H w)

theorem certify {R : Seven → Row} (p : Priced R) (a : Decomposes R)
    {n : ℕ} {H : Kernel (Fin n)} (h : Free H) : Certified H := by
  intro w ho
  obtain ⟨z⟩ := a n H h w ho.1
  let e := (Fintype.equivFin (Fin 7 → Fin n)).symm
  refine ⟨{ rows := Fintype.card (Fin 7 → Fin n)
            terms := z.terms
            r := fun i => R (sample H (e i))
            μ := fun i => iid w (e i)
            μpos := fun i => Finset.prod_nonneg fun j _ => ho.1.1 _
            normalization := ?_
            positive := fun i => (price_of_int _ (p _ (pullback h (e i)))).1
            price := fun i => (price_of_int _ (p _ (pullback h (e i)))).2
            t := z.t
            c := z.c
            cpos := z.cpos
            identity := ?_ }⟩
  · exact (Equiv.sum_comp e (iid w)).trans (normalized w ho.1)
  · exact (Equiv.sum_comp e (fun x => iid w x *
      ((R (sample H x)).num - energy H w * (R (sample H x)).den))).trans z.identity

/-- Reduction of the ordinary asymptotic problem to the price and exact
    decomposition for one fixed row function. -/
theorem tetrahedron_of_rows {R : Seven → Row} (p : Priced R) (a : Decomposes R)
    (H : ∀ n : ℕ, Kernel (Fin n)) (h : ∀ n, Free (H n))
    (π : ℝ) (lim : Tendsto (fun n => density (H n)) atTop (𝓝 π)) : π ≤ U :=
  density_bound H π (Eventually.of_forall fun n => certify p a (h n)) lim

#print axioms affine
#print axioms price_of_int
#print axioms normalized
#print axioms tetrahedron_of_rows
end Nexus
