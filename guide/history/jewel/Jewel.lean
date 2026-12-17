import Orient
namespace Jewel
noncomputable section
set_option maxHeartbeats 1500000

theorem twoFlips (b c x y : ℝ) :
    b^2*(2*x*(1-x))+c^2*(2*y*(1-y))+2*b*c*(x*(1-y)+y*(1-x)) ≤
    (b+c)^2/2 := by
  linarith only [sq_nonneg (b*(1-2*x)+c*(1-2*y))]

theorem frontGroup {a s p : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hu : a+s=1) (hp : 5/9 ≤ p) :
    (a^3+3*a^2*s+3*a*s^2)/2+s^3*p < p := by
  have ht : 0 < 1-s^3 := by
    have hx := mul_pos ha (show 0 < 1+s+s^2 by positivity)
    nlinarith only [hx,congrArg (fun z : ℝ => z*(1+s+s^2)) hu]
  have h := mul_pos (show 0 < p-1/2 by linarith) ht
  linarith only [h,congrArg (fun z : ℝ => z^3) hu]

theorem cost {a b c r s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : b ≤ a) (hac : c ≤ a) (hr : r ≤ 1/2) (hs : s ≤ 1/2) :
    a*b*c*(1/4-r*s) ≤ a^2*b*(1/2-r)+a^2*c*(1/2-s) := by
  have d : a*b*c*(1/4-r*s) ≤ a*b*c*((1/2-r)/2+(1/2-s)/2) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hs)]
  linarith only [d,mul_nonneg (show 0 ≤ a*b by positivity)
    (mul_nonneg (show 0 ≤ a-c/2 by linarith) (sub_nonneg.mpr hr)),
    mul_nonneg (show 0 ≤ a*c by positivity)
    (mul_nonneg (show 0 ≤ a-b/2 by linarith) (sub_nonneg.mpr hs))]

theorem triple {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27*a*b*c ≤ (a+b+c)^3 ∧ 3*a*b*c ≤ a^3+b^3+c^3 := by
  constructor
  · linarith only [show 0 ≤ (a+b-2*c)^2*(4*(a+b)+c) by positivity,
      show 0 ≤ c*(a-b)^2 by positivity]
  · linarith only [show 0 ≤ (a+b+c)*((a-b)^2+(b-c)^2+(c-a)^2) by positivity]

theorem allC {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
   (a+b+c)^3/2 - (a^3+b^3+c^3)/4 + 9*a*b*c/4 ≤ (5:ℝ)/9*(a+b+c)^3 := by
  obtain ⟨h,g⟩ := triple ha hb hc
  linarith
theorem gCap {x y r : ℝ} (hy : y ≤ 1) (he : x ≤ y)
    (hr : r ≤ x*(1-x)+x^2/2) : r ≤ y-y^2/2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ 2-y-x by linarith)]
theorem gram {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a ≤ 2) (ht : b ≤ 2)
    (h : 4 ≤ a*b) : a=2 ∧ b=2 := by
  constructor <;> nlinarith
theorem signs (a b c : ℝ) :
    ((1+a)*(1+b)*(1+c)+(1+a)*(1-b)*(1-c)+(1-a)*(1+b)*(1-c)+
    (1-a)*(1-b)*(1+c))/4=1+a*b*c := by ring
end
end Jewel
