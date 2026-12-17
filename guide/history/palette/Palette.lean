import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace Palette
noncomputable section
set_option maxHeartbeats 2000000

def cap (a b c : ℝ) : ℝ := 5/9*(a+b+c)^3 -
  (a+b+c)*((a-b)^2+(b-c)^2+(c-a)^2)/144
def cyc (a b c : ℝ) : ℝ := 6*a*b*c+3*(a^2*b+b^2*c+c^2*a)
def trans (a b c : ℝ) : ℝ := 3*(a^2*(b+c)+b^2*c+a*b*c)

lemma small {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    5/9*(a+b+c)^3-(a+b+c)^3/72 ≤ cap a b c := by
  unfold cap
  linarith only [show 0 ≤ (a+b+c)*(a*b+b*c+c*a) by positivity]

theorem transitive {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    trans a b c ≤ 5/9*(a+b+c)^3-(a+b+c)^3/72 := by
  have e : 0 ≤ a*((78*a-99*(b+c))^2+27*(b+c)^2)/156+7*(b+c)^3 := by positivity
  have f : 0 ≤ a*(b-c)^2 := by positivity
  have g : 0 ≤ (b-2*c)^2*(4*b+c*1) := by positivity
  unfold trans
  linarith only [e,f,g]

theorem sink {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    3*c*(a+b)^2 ≤ cap a b c := by
  apply le_trans _ (small ha hb hc)
  linarith only [show 0 ≤ (a+b-2*c)^2*(4*(a+b)+c) by positivity,
    show 0 ≤ (a+b+c)^3 by positivity]

lemma minLast {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    cyc (x+z) (y+z) z ≤ cap (x+z) (y+z) z := by
  unfold cyc cap
  have e : 0 ≤ 2*z/3*((x-y)^2+x^2+y^2)+(x*((x-2*y)^2+y^2)+y^3)/3 := by positivity
  have f : 0 ≤ (x+y+3*z)*((x-y)^2+y^2+x^2) := by positivity
  linarith only [e,f]

theorem cycle {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    cyc a b c ≤ cap a b c := by
  have aux {u v w : ℝ} (h : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) :
      cyc u v w ≤ cap u v w := by
    simpa only [sub_add_cancel] using minLast (sub_nonneg.mpr hu) (sub_nonneg.mpr hv) h
  rcases le_total a b with h | h
  · rcases le_total c a with k | k
    · exact aux hc k (k.trans h)
    · convert aux ha h k using 1 <;> simp only [cyc,cap] <;> ring
  · rcases le_total c b with k | k
    · exact aux hc (k.trans h) k
    · convert aux hb k h using 1 <;> simp only [cyc,cap] <;> ring
end
end Palette
