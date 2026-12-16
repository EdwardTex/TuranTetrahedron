import FiniteGain
noncomputable section
namespace Tide.Center
set_option maxHeartbeats 2000000

lemma peak (x : ℝ) (hx : 0 ≤ x) (hh : x ≤ 1) : 48/5*x^4*(1-x) ≤ 1 := by
  by_cases h2 : x ≤ 1/2
  ·
    have ha : 0 ≤ x := by linarith
    have hb : 0 ≤ (1/2-x) := by linarith
    have h : 0 ≤ (32)*x^0*(1/2-x)^5 + (160)*x^1*(1/2-x)^4 + (320)*x^2*(1/2-x)^3 + (320)*x^3*(1/2-x)^2 + (704/5)*x^4*(1/2-x)^1 + (112/5)*x^5*(1/2-x)^0 := by positivity
    linarith only [h]
  ·
    have ha : 0 ≤ (x-1/2) := by linarith
    have hb : 0 ≤ (1-x) := by linarith
    have h : 0 ≤ (112/5)*(x-1/2)^0*(1-x)^5 + (416/5)*(x-1/2)^1*(1-x)^4 + (448/5)*(x-1/2)^2*(1-x)^3 + (64/5)*(x-1/2)^3*(1-x)^2 + (32/5)*(x-1/2)^4*(1-x)^1 + (32)*(x-1/2)^5*(1-x)^0 := by positivity
    linarith only [h]

lemma left (x : ℝ) (hx : 0 ≤ x) (hh : x ≤ 1) : mass x ^ 2 * (2-3*x) ≤ 5/24 := by
  unfold mass
  by_cases h2 : x ≤ 1/2
  ·
    by_cases h4 : x ≤ 1/4
    ·
      have ha : 0 ≤ x := by linarith
      have hb : 0 ≤ (1/4-x) := by linarith
      have h : 0 ≤ (640/3)*x^0*(1/4-x)^5 + (3200/3)*x^1*(1/4-x)^4 + (4864/3)*x^2*(1/4-x)^3 + (3136/3)*x^3*(1/4-x)^2 + (896/3)*x^4*(1/4-x)^1 + (100/3)*x^5*(1/4-x)^0 := by positivity
      linarith only [h]
    ·
      by_cases h6 : x ≤ 3/8
      ·
        have ha : 0 ≤ (x-1/4) := by linarith
        have hb : 0 ≤ (3/8-x) := by linarith
        have h : 0 ≤ (3200/3)*(x-1/4)^0*(3/8-x)^5 + (9664/3)*(x-1/4)^1*(3/8-x)^4 + (11072/3)*(x-1/4)^2*(3/8-x)^3 + (7904/3)*(x-1/4)^3*(3/8-x)^2 + (4840/3)*(x-1/4)^4*(3/8-x)^1 + (1580/3)*(x-1/4)^5*(3/8-x)^0 := by positivity
        linarith only [h]
      ·
        have ha : 0 ≤ (x-3/8) := by linarith
        have hb : 0 ≤ (1/2-x) := by linarith
        have h : 0 ≤ (1580/3)*(x-3/8)^0*(1/2-x)^5 + (10960/3)*(x-3/8)^1*(1/2-x)^4 + (32384/3)*(x-3/8)^2*(1/2-x)^3 + (46592/3)*(x-3/8)^3*(1/2-x)^2 + (31744/3)*(x-3/8)^4*(1/2-x)^1 + (8192/3)*(x-3/8)^5*(1/2-x)^0 := by positivity
        linarith only [h]
  ·
    have ha : 0 ≤ (x-1/2) := by linarith
    have hb : 0 ≤ (1-x) := by linarith
    have h : 0 ≤ (8/3)*(x-1/2)^0*(1-x)^5 + (76/3)*(x-1/2)^1*(1-x)^4 + (248/3)*(x-1/2)^2*(1-x)^3 + (296/3)*(x-1/2)^3*(1-x)^2 + (100/3)*(x-1/2)^4*(1-x)^1 + (20/3)*(x-1/2)^5*(1-x)^0 := by positivity
    linarith only [h]

lemma half (x : ℝ) (hx : 0 ≤ x) (hh : x ≤ 1) : mass x ^ 2 * (3*(1-x)/2) ≤ 5/24 := by
  unfold mass
  by_cases h2 : x ≤ 1/2
  ·
    by_cases h4 : x ≤ 1/4
    ·
      have ha : 0 ≤ x := by linarith
      have hb : 0 ≤ (1/4-x) := by linarith
      have h : 0 ≤ (640/3)*x^0*(1/4-x)^5 + (3200/3)*x^1*(1/4-x)^4 + (5248/3)*x^2*(1/4-x)^3 + (3808/3)*x^3*(1/4-x)^2 + (1256/3)*x^4*(1/4-x)^1 + (154/3)*x^5*(1/4-x)^0 := by positivity
      linarith only [h]
    ·
      by_cases h6 : x ≤ 3/8
      ·
        have ha : 0 ≤ (x-1/4) := by linarith
        have hb : 0 ≤ (3/8-x) := by linarith
        have h : 0 ≤ (4928/3)*(x-1/4)^0*(3/8-x)^5 + (16864/3)*(x-1/4)^1*(3/8-x)^4 + (20768/3)*(x-1/4)^2*(3/8-x)^3 + (11120/3)*(x-1/4)^3*(3/8-x)^2 + (2500/3)*(x-1/4)^4*(3/8-x)^1 + (230/3)*(x-1/4)^5*(3/8-x)^0 := by positivity
        linarith only [h]
      ·
        by_cases h8 : x ≤ 7/16
        ·
          have ha : 0 ≤ (x-3/8) := by linarith
          have hb : 0 ≤ (7/16-x) := by linarith
          have h : 0 ≤ (7360/3)*(x-3/8)^0*(7/16-x)^5 + (15200/3)*(x-3/8)^1*(7/16-x)^4 + (14560/3)*(x-3/8)^2*(7/16-x)^3 + (25648/3)*(x-3/8)^3*(7/16-x)^2 + (31292/3)*(x-3/8)^4*(7/16-x)^1 + (12382/3)*(x-3/8)^5*(7/16-x)^0 := by positivity
          linarith only [h]
        ·
          have ha : 0 ≤ (x-7/16) := by linarith
          have hb : 0 ≤ (1/2-x) := by linarith
          have h : 0 ≤ (12382/3)*(x-7/16)^0*(1/2-x)^5 + (92528/3)*(x-7/16)^1*(1/2-x)^4 + (270592/3)*(x-7/16)^2*(1/2-x)^3 + (378880/3)*(x-7/16)^3*(1/2-x)^2 + (253952/3)*(x-7/16)^4*(1/2-x)^1 + (65536/3)*(x-7/16)^5*(1/2-x)^0 := by positivity
          linarith only [h]
  ·
    have ha : 0 ≤ (x-1/2) := by linarith
    have hb : 0 ≤ (1-x) := by linarith
    have h : 0 ≤ (2/3)*(x-1/2)^0*(1-x)^5 + (28/3)*(x-1/2)^1*(1-x)^4 + (128/3)*(x-1/2)^2*(1-x)^3 + (200/3)*(x-1/2)^3*(1-x)^2 + (100/3)*(x-1/2)^4*(1-x)^1 + (20/3)*(x-1/2)^5*(1-x)^0 := by positivity
    linarith only [h]

lemma mid (x : ℝ) (hx : 0 ≤ x) (hh : x ≤ 1) : mass x ^ 2 * (3*x/2+3/20*(1-3*x^2)) ≤ 5/24 := by
  unfold mass
  by_cases h2 : x ≤ 1/2
  ·
    have ha : 0 ≤ x := by linarith
    have hb : 0 ≤ (1/2-x) := by linarith
    have h : 0 ≤ (40/3)*x^0*(1/2-x)^6 + (80)*x^1*(1/2-x)^5 + (952/5)*x^2*(1/2-x)^4 + (2848/15)*x^3*(1/2-x)^3 + (80)*x^4*(1/2-x)^2 + (64/5)*x^5*(1/2-x)^1 + (11/15)*x^6*(1/2-x)^0 := by positivity
    linarith only [h]
  ·
    by_cases h4 : x ≤ 3/4
    ·
      by_cases h6 : x ≤ 5/8
      ·
        have ha : 0 ≤ (x-1/2) := by linarith
        have hb : 0 ≤ (5/8-x) := by linarith
        have h : 0 ≤ (45056/15)*(x-1/2)^0*(5/8-x)^6 + (47104/5)*(x-1/2)^1*(5/8-x)^5 + (8960)*(x-1/2)^2*(5/8-x)^4 + (41728/15)*(x-1/2)^3*(5/8-x)^3 + (17392/5)*(x-1/2)^4*(5/8-x)^2 + (5336)*(x-1/2)^5*(5/8-x)^1 + (6295/3)*(x-1/2)^6*(5/8-x)^0 := by positivity
        linarith only [h]
      ·
        have ha : 0 ≤ (x-5/8) := by linarith
        have hb : 0 ≤ (3/4-x) := by linarith
        have h : 0 ≤ (6295/3)*(x-5/8)^0*(3/4-x)^6 + (19844)*(x-5/8)^1*(3/4-x)^5 + (380092/5)*(x-5/8)^2*(3/4-x)^4 + (442016/3)*(x-5/8)^3*(3/4-x)^3 + (762352/5)*(x-5/8)^4*(3/4-x)^2 + (401728/5)*(x-5/8)^5*(3/4-x)^1 + (254144/15)*(x-5/8)^6*(3/4-x)^0 := by positivity
        linarith only [h]
    ·
      have ha : 0 ≤ (x-3/4) := by linarith
      have hb : 0 ≤ (1-x) := by linarith
      have h : 0 ≤ (3971/15)*(x-3/4)^0*(1-x)^6 + (11272/5)*(x-3/4)^1*(1-x)^5 + (38032/5)*(x-3/4)^2*(1-x)^4 + (193792/15)*(x-3/4)^3*(1-x)^3 + (57856/5)*(x-3/4)^4*(1-x)^2 + (5120)*(x-3/4)^5*(1-x)^1 + (2560/3)*(x-3/4)^6*(1-x)^0 := by positivity
      linarith only [h]

lemma endpt (x : ℝ) (hx : 0 ≤ x) (hh : x ≤ 1) : mass x ^ 2 * (3*x-1+3/5*x*(2-3*x)) ≤ 5/24 := by
  unfold mass
  by_cases h2 : x ≤ 1/2
  ·
    have ha : 0 ≤ x := by linarith
    have hb : 0 ≤ (1/2-x) := by linarith
    have h : 0 ≤ (40/3)*x^0*(1/2-x)^6 + (80)*x^1*(1/2-x)^5 + (264)*x^2*(1/2-x)^4 + (4864/15)*x^3*(1/2-x)^3 + (168)*x^4*(1/2-x)^2 + (184/5)*x^5*(1/2-x)^1 + (44/15)*x^6*(1/2-x)^0 := by positivity
    linarith only [h]
  ·
    by_cases h4 : x ≤ 3/4
    ·
      by_cases h6 : x ≤ 5/8
      ·
        have ha : 0 ≤ (x-1/2) := by linarith
        have hb : 0 ≤ (5/8-x) := by linarith
        have h : 0 ≤ (180224/15)*(x-1/2)^0*(5/8-x)^6 + (262144/5)*(x-1/2)^1*(5/8-x)^5 + (89088)*(x-1/2)^2*(5/8-x)^4 + (1122304/15)*(x-1/2)^3*(5/8-x)^3 + (33600)*(x-1/2)^4*(5/8-x)^2 + (8960)*(x-1/2)^5*(5/8-x)^1 + (4540/3)*(x-1/2)^6*(5/8-x)^0 := by positivity
        linarith only [h]
      ·
        have ha : 0 ≤ (x-5/8) := by linarith
        have hb : 0 ≤ (3/4-x) := by linarith
        have h : 0 ≤ (4540/3)*(x-5/8)^0*(3/4-x)^6 + (9200)*(x-5/8)^1*(3/4-x)^5 + (34800)*(x-5/8)^2*(3/4-x)^4 + (1165696/15)*(x-5/8)^3*(3/4-x)^3 + (464832/5)*(x-5/8)^4*(3/4-x)^2 + (55040)*(x-5/8)^5*(3/4-x)^1 + (190208/15)*(x-5/8)^6*(3/4-x)^0 := by positivity
        linarith only [h]
    ·
      have ha : 0 ≤ (x-3/4) := by linarith
      have hb : 0 ≤ (1-x) := by linarith
      have h : 0 ≤ (2972/15)*(x-3/4)^0*(1-x)^6 + (9232/5)*(x-3/4)^1*(1-x)^5 + (33792/5)*(x-3/4)^2*(1-x)^4 + (36608/3)*(x-3/4)^3*(1-x)^3 + (56832/5)*(x-3/4)^4*(1-x)^2 + (5120)*(x-3/4)^5*(1-x)^1 + (2560/3)*(x-3/4)^6*(1-x)^0 := by positivity
      linarith only [h]

def cost (m b e : ℝ) :=
  b+(3*m-1)*e + 3/5*((1-2*m)*b+m*(2-3*m)*e)*e

lemma ceiling (m b e : ℝ) (hm : 1/3 ≤ m) (hu : m ≤ 2/3)
    (he : 0 ≤ e) (he' : e ≤ 1) (hb : b+e ≤ 1) (hh : 2*b+e ≤ 3/2) :
    mass m ^ 2 * cost m b e ≤ 5/24 := by
  have hl : 0 ≤ m := by linarith
  have ht : m ≤ 1 := by linarith
  have mono (v : ℝ) (h : b ≤ v) : cost m b e ≤ cost m v e := by
    have hh' : 0 ≤ 1+3/5*(1-2*m)*e := by
      linarith only [he',mul_le_of_le_one_left he ht]
    unfold cost
    linarith only [mul_nonneg (sub_nonneg.mpr h) hh']
  have h0 : mass m ^ 2 * cost m (3/4) 0 ≤ 5/24 := by
    unfold cost mass
    linarith only [central m hl ht]
  have h1 : mass m ^ 2 * cost m (1/2) (1/2) ≤ 5/24 := by
    unfold cost
    linarith only [mid m hl ht]
  have h2 : mass m ^ 2 * cost m 0 1 ≤ 5/24 := by
    unfold cost
    linarith only [endpt m hl ht]
  by_cases lo : e ≤ 1/2
  · have v := mono (3/4-e/2) (by linarith)
    have c : 0 ≤ -1/2+3*m-3*m^2 := by
      linarith only [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hu)]
    have w : cost m (3/4-e/2) e ≤
        (1-2*e)*cost m (3/4) 0 + (2*e)*cost m (1/2) (1/2) := by
      unfold cost
      linarith only [mul_nonneg c (mul_nonneg he (sub_nonneg.mpr lo))]
    linarith only [mul_le_mul_of_nonneg_left (v.trans w) (sq_nonneg (mass m)),
      mul_le_mul_of_nonneg_left h0 (show 0 ≤ 1-2*e by linarith),
      mul_le_mul_of_nonneg_left h1 he]
  · have v := mono (1-e) (by linarith)
    have c : 0 ≤ -1+4*m-3*m^2 := by
      linarith only [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr ht)]
    have w : cost m (1-e) e ≤
        (2-2*e)*cost m (1/2) (1/2) + (2*e-1)*cost m 0 1 := by
      unfold cost
      linarith only [mul_nonneg c (mul_nonneg (show 0 ≤ e-1/2 by linarith) (sub_nonneg.mpr he'))]
    linarith only [mul_le_mul_of_nonneg_left (v.trans w) (sq_nonneg (mass m)),
      mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr he'),
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*e-1 by linarith)]

lemma validStep (a b c d m : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hb' : b ≤ 1) (hc' : c ≤ 1) (hd' : d ≤ 1)
    (hm : 0 ≤ m) (hm' : m ≤ 1) : 2*m*(12/5*diff a b c d m) ≤ 1 := by
  by_cases h : m ≤ 5/6
  · linarith only [h,mul_le_mul_of_nonneg_left (atMost a b c d m ha hb hc hb' hc' hd' hm hm') hm]
  have hn : 0 ≤ 1-m := by linarith
  have bound : diff a b c d m ≤ mass m*m^2 := by
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ mass m by unfold mass; positivity)
    linarith only [mul_nonneg ha (sq_nonneg (1-m)),
      mul_nonneg hb (mul_nonneg hn (show 0 ≤ 3*m-1 by linarith)),
      mul_nonneg hc (mul_nonneg hm (show 0 ≤ 3*m-2 by linarith)),
      mul_le_mul_of_nonneg_left hd' (sq_nonneg m)]
  unfold mass at bound
  linarith only [peak m hm hm',mul_le_mul_of_nonneg_left bound hm]


end Tide.Center
