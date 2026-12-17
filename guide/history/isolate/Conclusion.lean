import Isolate
import Range
import Split

namespace Bands
set_option maxHeartbeats 2400000

-- The two scalar envelopes of a three-step cycle. A is the maximum
-- divided by the span. In the first case the two upward steps are q and 1-q.
theorem cycleOne {A q d T : ℝ} (ha : 1 ≤ A) (hq : 0 ≤ q) (hp : q ≤ 1)
    (hh : 12*A*d ≤ (A-1)^3*(A+3))
    (hl : d ≤ (A-1)/3+32/147)
    (coarse : T ≤ Split.one (A-1) (A/15) q d)
    (joint : 8 ≤ A → T ≤ 2+min (2*(A/15)^3/5) (17/4*(A/15))-
      ((A-1-19/4*(A/15))*(q^2+(1-q)^2)+1/3-(1-q)*q^2)) :
    T ≤ -A/500 := by
  rcases le_total A 5 with hs|hs
  · have h : 125*(A/15)^3 ≤ (A-1)+1 := by linarith [tiny ha hs]
    have hu : 0 ≤ A/15 := by linarith
    have hw : 12*((A-1)+1)*d ≤ (A-1)^3*((A-1)+4) := by linarith only [hh]
    rcases le_total (A-1) 1 with hm|hm
    · have de := Split.hole (show 0 ≤ A-1 by linarith) hw
        (show (0:ℝ) ≤ 21/100 by norm_num) hm (by norm_num)
      linarith only [coarse,Split.oneSmall (by linarith : 0 ≤ A-1) hu hq hp (by linarith only [de] : d ≤ 21*(A-1)/100) h]
    · linarith only [coarse,Split.oneLarge hm hu hq hw hl h]
  rcases le_total A 8 with hm|hm
  · have head : (A-1-A/15)/2+1/6 ≤
        (A-1-A/15)*(q^2+(1-q)^2)+1/3-(1-q)*q^2 := by
      linarith only [path hs hq hp,
        mul_nonneg (show 0 ≤ A by linarith) (sq_nonneg (q-1/2))]
    unfold Split.one at coarse
    linarith only [coarse,head,hl,smallOne hs hm]
  have hb := joint hm
  rcases le_total A 42 with hg|hg
  · linarith only [hb,path hs hq hp,midOne hm hg,
      min_le_left (2*(A/15)^3/5) (17/4*(A/15))]
  · linarith only [hb,path hs hq hp,largeOne hg,
      min_le_right (2*(A/15)^3/5) (17/4*(A/15))]

theorem cycleTwo {A d T : ℝ} (ha : 1 ≤ A)
    (hl : d ≤ 3*A^3/64+(A-1)^3/3) (hr : d ≤ A/3)
    (coarse : T ≤ Split.two (A-1) (A/15) d)
    (joint : 12 ≤ A → T ≤ 2+17/4*(A/15)-(A-1-19/4*(A/15))-1/3) :
    T ≤ -A/500 := by
  rcases le_total A 5 with hs|hs
  · have h : 125*(A/15)^3 ≤ (A-1)+1 := by linarith [tiny ha hs]
    have hu : 0 ≤ A/15 := by linarith
    have hl' : d ≤ 3*((A-1)+1)^3/64+(A-1)^3/3 := by linarith only [hl]
    have hr' : d ≤ ((A-1)+1)/3 := by linarith only [hr]
    linarith only [coarse,Split.twoDrops (by linarith : 0 ≤ A-1) hu h hl' hr']
  rcases le_total A 12 with hm|hm
  · unfold Split.two at coarse
    linarith only [coarse,hr,smallTwo hs hm]
  · linarith only [joint hm,largeTwo hm]

#print axioms cycleOne
#print axioms cycleTwo
end Bands

-- A scalar obstruction only. No hypergraph is asserted to attain this sum.
theorem Bands.barrier :
    (let a : ℝ := 5;
    let x : ℝ := 1/5;
    let y : ℝ := 1/3;
    let r := y-x;
    -(7/12-y)+(1+x)^3/3-a*x^2-2*x^3/3-(a+x)*r^2-r^3/3=1111/40500) := by
  norm_num
#print axioms Bands.barrier

theorem Bands.constantBarrier (c : ℝ) (hc : c ≤ 19/27) :
    (let a : ℝ := 3;
    let x : ℝ := 1/5;
    let y : ℝ := 1/3;
    let r := y-x;
    229/10125 ≤ -(c-y)+(1+x)^3/3-a*x^2-2*x^3/3-(a+x)*r^2-r^3/3) := by
  dsimp
  linarith
#print axioms Bands.constantBarrier
