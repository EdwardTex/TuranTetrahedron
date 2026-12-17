import CommonLoss
namespace Fractional.Law
noncomputable section
variable {V : Type} [Fintype V]
variable (μ : Law V)
set_option maxHeartbeats 2000000

def wt (F H : V → V → V → ℝ) (i j k : V) := F i j k*H i j k
def traceMass (F : V → V → V → ℝ) (i j : V) := μ.avg (F i j)
def absent (D : V → V → ℝ) (F H : V → V → V → ℝ) (i j : V) :=
  μ.avg fun k => (D i j-F i j k)*(1-H i j k)
def spare (d t a r : ℝ) := (2*a-t-r)^2+r*(2*d-2*t-r)

lemma scoreFour (F H : V → V → V → ℝ)
    (fc : ∀ i j k, F i j k = F j k i) (fn : ∀ i j k, 0 ≤ F i j k)
    (cyc : ∀ i j k, H i j k = H j k i)
    (sym : ∀ i j k, H i j k = H j i k)
    (hb : ∀ i j k, H i j k = 0 ∨ H i j k = 1)
    (free : ∀ i j k l, H i j k + H i j l + H k l i + H k l j ≤ 3) :
    μ.tri (wt F H) ≤ 3*μ.edge (fun i j =>
      μ.traceMass (wt F H) i j*(1-μ.traceMass H i j)) := by
  let g := fun i j k => wt F H i j k*(1-μ.traceMass H i j)
  have fcyc (i j k) : wt F H i j k = wt F H j k i := by
    unfold wt;rw [cyc i j k,fc i j k]
  have z : ∀ i j k, wt F H i j k ≤ g i j k+g j k i+g k i j := by
    intro i j k
    unfold g
    rw [← fcyc j k i,← fcyc i j k]
    rcases hb i j k with e|e
    · simp [wt,e]
    have v : μ.avg (fun l => H i j l+H j k l+H k i l) ≤ 2 := by
      apply μ.le
      intro l
      have a := free i j k l
      rw [← cyc i k l,← cyc j k l,sym i k l] at a
      linarith only [a,e]
    simp only [add] at v
    have hn : 0 ≤ wt F H i j k := by simpa [wt,e] using fn i j k
    unfold traceMass
    linarith only [mul_le_mul_of_nonneg_left v hn]
  have b := μ.triMono z
  rw [sum3] at b
  unfold tri g at b
  simp only [right] at b
  exact b

lemma spareNonneg {d t a r : ℝ} (h : 0 ≤ r) (g : r ≤ d-t) :
    r^2 ≤ spare d t a r := by
  unfold spare
  linarith only [sq_nonneg (2*a-t-r),mul_nonneg h (sub_nonneg.mpr g)]

lemma exactPair {a r h t d : ℝ} (pos : 0 ≤ d)
    (bal : r = d*(1-h)-t+a) (zero : d = 0 → a = 0 ∧ t = 0) :
    4*(a*(1-h))+spare d t a r/d = t^2/d+2*r := by
  rcases pos.eq_or_lt with e|e
  · obtain ⟨u,v⟩ := zero e.symm
    rw [bal,u,v,←e];ring_nf
  unfold spare
  rw [bal]
  field_simp
  ring

theorem residual (D : V → V → ℝ) (F H : V → V → V → ℝ)
    (fc : ∀ i j k, F i j k = F j k i) (fn : ∀ i j k, 0 ≤ F i j k)
    (dn : ∀ i j, 0 ≤ D i j) (fd : ∀ i j k, F i j k ≤ D i j)
    (cyc : ∀ i j k, H i j k = H j k i)
    (sym : ∀ i j k, H i j k = H j i k)
    (hb : ∀ i j k, H i j k = 0 ∨ H i j k = 1)
    (free : ∀ i j k l, H i j k + H i j l + H k l i + H k l j ≤ 3) :
    let t := μ.traceMass F
    let a := μ.traceMass (wt F H)
    let r := μ.absent D F H
    4*μ.tri (wt F H) + 3*μ.edge (fun i j => spare (D i j) (t i j) (a i j) (r i j)/D i j)
      ≤ 3*μ.edge (fun i j => t i j^2/D i j) + 6*μ.edge r := by
  intro t a r
  have pair (i j : V) : 4*(a i j*(1-μ.traceMass H i j))+
        spare (D i j) (t i j) (a i j) (r i j)/D i j =
        t i j^2/D i j + 2*r i j := by
    apply exactPair (dn i j)
    · have u : r i j = μ.avg (fun k => D i j*(1-H i j k)-F i j k+F i j k*H i j k) := by
        exact congrArg μ.avg (funext fun k => by ring)
      unfold traceMass t a
      unfold traceMass wt
      rw [u]
      simp only [add,left,sub,const]
    intro e
    have f (k : V) : F i j k = 0 := (fd i j k).trans_eq e |>.antisymm (fn i j k)
    change μ.avg (fun k => F i j k*H i j k) = 0 ∧ μ.avg (fun k => F i j k) = 0
    simp [f]
  have all := congrArg μ.avg (funext fun i => congrArg μ.avg (funext (pair i)))
  simp only [add,left] at all
  have first := μ.scoreFour F H fc fn cyc sym hb free
  change _ ≤ 3*μ.edge (fun i j => a i j*(1-μ.traceMass H i j)) at first
  unfold edge at *
  linarith only [all,first]
#print axioms scoreFour
#print axioms exactPair
#print axioms spareNonneg
#print axioms residual
end
end Fractional.Law
