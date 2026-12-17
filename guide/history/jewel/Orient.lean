import Palette
namespace Palette
noncomputable section
set_option maxHeartbeats 4000000
def One (x y : ℝ) := (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1)
def val (a b c x u y v z w t : ℝ) :=
  3*(a^2*b*x+b^2*a*u+b^2*c*y+c^2*b*v+c^2*a*z+a^2*c*w)+6*a*b*c*t
theorem orient {a b c x u y v z w t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : One x u) (hy : One y v) (hz : One z w)
    (ht : t ≤ 1)
    (pa : x = 1 → w = 1 → t ≤ 1/2)
    (pb : y = 1 → u = 1 → t ≤ 1/2)
    (pc : z = 1 → v = 1 → t ≤ 1/2) :
    val a b c x u y v z w t ≤ cap a b c := by
  have tv := mul_le_mul_of_nonneg_left ht (show 0 ≤ a*b*c by positivity)
  have ta := fun h k => mul_le_mul_of_nonneg_left (pa h k) (show 0 ≤ a*b*c by positivity)
  have tb := fun h k => mul_le_mul_of_nonneg_left (pb h k) (show 0 ≤ a*b*c by positivity)
  have tc := fun h k => mul_le_mul_of_nonneg_left (pc h k) (show 0 ≤ a*b*c by positivity)
  clear pa pb pc
  unfold val cap
  rcases hx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases hy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have q := cycle ha hb hc
    simp only [cyc,trans,cap] at q
    linarith only [q, tv, show 0 ≤ a^2*b by positivity, show 0 ≤ b^2*c by positivity, show 0 ≤ c^2*a by positivity]
  · have q := cycle ha hb hc
    simp only [cyc,trans,cap] at q
    linarith only [q, tv, show 0 ≤ a^2*b by positivity, show 0 ≤ b^2*c by positivity]
  · have q := cycle ha hc hb
    simp only [cyc,trans,cap] at q
    linarith only [q, tv, show 0 ≤ b^2*a by positivity, show 0 ≤ c^2*b by positivity]
  · have q := cycle ha hb hc
    simp only [cyc,trans,cap] at q
    linarith only [q, tv, show 0 ≤ a^2*b by positivity, show 0 ≤ c^2*a by positivity]
  · have q := cycle ha hb hc
    simp only [cyc,trans,cap] at q
    linarith only [q, tv, show 0 ≤ a^2*b by positivity]
  · have q := sink ha hb hc
    simp only [cyc,trans,cap] at q
    linarith only [q, tv]
  · have q := cycle ha hc hb
    simp only [cyc,trans,cap] at q
    linarith only [q, tv, show 0 ≤ a^2*c by positivity, show 0 ≤ b^2*a by positivity]
  · have q := le_trans (transitive hc ha hb) (small hc ha hb)
    simp only [cyc,trans,cap] at q
    linarith only [q, tc rfl rfl, show 0 ≤ a^2*b by positivity]
  · have q := cycle ha hc hb
    simp only [cyc,trans,cap] at q
    linarith only [q, tv, show 0 ≤ b^2*a by positivity]
  · have q := cycle ha hb hc
    simp only [cyc,trans,cap] at q
    linarith only [q, tv, show 0 ≤ b^2*c by positivity, show 0 ≤ c^2*a by positivity]
  · have q := cycle ha hb hc
    simp only [cyc,trans,cap] at q
    linarith only [q, tv, show 0 ≤ b^2*c by positivity]
  · have q := le_trans (transitive ha hb hc) (small ha hb hc)
    simp only [cyc,trans,cap] at q
    linarith only [q, ta rfl rfl, show 0 ≤ b^2*c by positivity]
  · have q := cycle ha hb hc
    simp only [cyc,trans,cap] at q
    linarith only [q, tv, show 0 ≤ c^2*a by positivity]
  · have q := cycle ha hb hc
    simp only [cyc,trans,cap] at q
    linarith only [q, tv]
  · have q := le_trans (transitive ha hb hc) (small ha hb hc)
    simp only [cyc,trans,cap] at q
    linarith only [q, ta rfl rfl]
  · have q := sink ha hc hb
    simp only [cyc,trans,cap] at q
    linarith only [q, tv]
  · have q := le_trans (transitive hc ha hb) (small hc ha hb)
    simp only [cyc,trans,cap] at q
    linarith only [q, tc rfl rfl]
  · have q := le_trans (transitive ha hc hb) (small ha hc hb)
    simp only [cyc,trans,cap] at q
    linarith only [q, ta rfl rfl]
  · have q := cycle ha hc hb
    simp only [cyc,trans,cap] at q
    linarith only [q, tv, show 0 ≤ a^2*c by positivity, show 0 ≤ c^2*b by positivity]
  · have q := sink hb hc ha
    simp only [cyc,trans,cap] at q
    linarith only [q, tv]
  · have q := cycle ha hc hb
    simp only [cyc,trans,cap] at q
    linarith only [q, tv, show 0 ≤ c^2*b by positivity]
  · have q := le_trans (transitive hb ha hc) (small hb ha hc)
    simp only [cyc,trans,cap] at q
    linarith only [q, tb rfl rfl, show 0 ≤ a^2*c by positivity]
  · have q := le_trans (transitive hb hc ha) (small hb hc ha)
    simp only [cyc,trans,cap] at q
    linarith only [q, tb rfl rfl]
  · have q := le_trans (transitive hb ha hc) (small hb ha hc)
    simp only [cyc,trans,cap] at q
    linarith only [q, tb rfl rfl]
  · have q := cycle ha hc hb
    simp only [cyc,trans,cap] at q
    linarith only [q, tv, show 0 ≤ a^2*c by positivity]
  · have q := le_trans (transitive hc hb ha) (small hc hb ha)
    simp only [cyc,trans,cap] at q
    linarith only [q, tc rfl rfl]
  · have q := cycle ha hc hb
    simp only [cyc,trans,cap] at q
    linarith only [q, tv]
end
end Palette
