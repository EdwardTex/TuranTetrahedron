import Sums
import Rows
noncomputable section
namespace Braid
variable {V : Type} [Fintype V]

def old (i : J) (a : M) : ℝ :=
  (121*5 + 198*(val (tag i) : ℝ) + 243*(size a : ℝ)) / 3600
def fresh (i : J) (a b : M) (e : ℝ) : ℝ :=
  (121*(val (tag i) : ℝ) + 297*((size a : ℝ)+(size b : ℝ)) + 729*e) / 3600
def rate (i : J) := (price i : ℝ) / 1000000000000
def bias (i : J) := (bad i : ℝ) / 120000
def surplus (i j k : J) (a b : M) (e : ℝ) : ℝ :=
  (old i a - 5/9) + rate i*(fresh i a b e - 5/9) +
  (81/3600000000000000)*(dot i j k : ℝ) + bias i

lemma monotone (i j k : J) (a b : M) {e : ℝ} {y : ℤ} (he : e ≤ (y:ℝ)) :
    3600000000000000 * surplus i j k a b e ≤ (score i j k a b y : ℝ) := by
  have h : (0:ℝ) ≤ price i := by exact_mod_cast (pricesOK i).1
  unfold surplus old rate fresh score loss bias
  push_cast
  linarith only [mul_le_mul_of_nonneg_left he h]

lemma triangle (i j k : J) (a b c : M) (ha : pairOK i j a)
    (hb : pairOK j k b) (hc : pairOK k i c)
    {x y z : ℝ} (hx : x ≤ (tri a b c : ℝ)) (hy : y ≤ (tri a b c : ℝ))
    (hz : z ≤ (tri a b c : ℝ)) :
    surplus i j k a c x + surplus j k i b a y + surplus k i j c b z ≤ 0 := by
  have h : (score i j k a c (tri a b c) : ℝ) + score j k i b a (tri a b c) +
      score k i j c b (tri a b c) ≤ 0 := by exact_mod_cast rows i j k a ha b hb c hc
  linarith only [h,monotone i j k a c hx,monotone j k i b a hy,monotone k i j c b hz]

variable (w : V → ℝ) (u : V → J) (t : V → V → M) (f : V → V → V → ℝ)
def oldDegree := av w fun i => av w fun j => old (u i) (t i j)
def degree (i : V) := av w fun j => av w fun k =>
   fresh (u i) (t i j) (t k i) (f i j k)
def defects := av w fun i => (bad (u i) : ℝ)
def permits : Prop :=
  (∀ i j, pairOK (u i) (u j) (t i j)) ∧
  ∀ i j k, f i j k ≤ (tri (t i j) (t j k) (t k i) : ℝ)

lemma rotateTri (a b c : M) : tri b c a = tri a b c := by
  exact (by decide : ∀ a b c : M, tri b c a = tri a b c) a b c

lemma aggregate (hw : ∀ i, 0 ≤ w i) (hf : permits u t f) :
    triple w (fun i j k => surplus (u i) (u j) (u k) (t i j) (t k i) (f i j k)) ≤ 0 := by
  apply negative w hw
  intro i j k
  refine triangle _ _ _ _ _ _ (hf.1 i j) (hf.1 j k) (hf.1 k i) (hf.2 i j k) ?_ ?_
  · rw [← rotateTri]; exact hf.2 j k i
  · rw [← rotateTri,← rotateTri]; exact hf.2 k i j
end Braid
