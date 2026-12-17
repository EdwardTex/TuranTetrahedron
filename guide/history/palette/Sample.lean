import Table
namespace Palette
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
noncomputable section
variable {U : Type} [Fintype U]

structure Law (U : Type) [Fintype U] where
  p : U → ℝ
  pos : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

def E (μ : Law U) (f : U → ℝ) := ∑ i, μ.p i * f i
lemma eAdd (μ : Law U) (f g : U → ℝ) :
    E μ (fun i => f i + g i) = E μ f + E μ g := by
  simp [E,mul_add,Finset.sum_add_distrib]
lemma eMul (μ : Law U) (r : ℝ) (f : U → ℝ) :
    E μ (fun i => r * f i) = r * E μ f := by
  unfold E
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)
lemma eConst (μ : Law U) (r : ℝ) : E μ (fun _ => r) = r := by
  unfold E
  rw [← Finset.sum_mul, μ.total, one_mul]
lemma up (μ : Law U) (r : ℝ) (f : U → ℝ) (h : ∀ i, f i ≤ r) : E μ f ≤ r := by
  calc
    _ ≤ E μ (fun _ => r) := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.pos i)
    _ = _ := eConst μ r

def prob (μ : Law U) (f : U → U → U → ℝ) := E μ fun i => E μ fun j => E μ (f i j)
def density (μ : Law U) (m : Table U) (a b c : ℝ) :=
  val a b c (prob μ m.ab.f) (prob μ m.ab.g) (prob μ m.bc.f)
    (prob μ m.bc.g) (prob μ m.ca.f) (prob μ m.ca.g) (prob μ m.t)

def draw (μ : Law U) (m : Table U) (a b c : ℝ) :=
  E μ fun i => E μ fun j => E μ fun k =>
  E μ fun x => E μ fun u => E μ fun y => E μ fun v => E μ fun z => E μ fun w =>
    boxVal m a b c i j k x u y v z w

lemma expectation (μ : Law U) (m : Table U) (a b c : ℝ) :
    draw μ m a b c = density μ m a b c := by
  simp only [draw,density,prob,boxVal,val,div_eq_inv_mul,eConst,eAdd,eMul]
  ring

theorem main (μ : Law U) (m : Table U) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) : density μ m a b c ≤ cap a b c := by
  rw [← expectation]
  unfold draw
  iterate 9
    apply up
    intro
  apply pointwise m ha hb hc

theorem sharp (μ : Law U) (m : Table U) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (h : a+b+c=1) :
    density μ m a b c + ((a-b)^2+(b-c)^2+(c-a)^2)/144 ≤ 5/9 := by
  have k := main μ m ha hb hc
  unfold cap at k
  rw [h] at k
  linarith only [k]
end
end Palette
