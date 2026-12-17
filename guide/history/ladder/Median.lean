import Ladder
namespace Median
set_option maxHeartbeats 2400000
-- x,y,b are the masses of S13,S23,S12. h,u,v are intersections and l is triple.
lemma low {x y b h u v l P : ℝ}
    (hlu : l ≤ u) (hlv : l ≤ v)
    (hu : u-l ≤ x-h) (hv : v-l ≤ y-h)
    (hb : u+v-l ≤ b) (hh : 0 ≤ h)
    (hP : x^2+y^2+b^2-h^2-u^2-v^2+2*l^2 ≤ P)
    (hsmall : 2*b ≤ (x+y)/2) :
    b^2+((x+y)/2)^2 ≤ P := by
  let L := u+v-2*l
  let R := x+y-2*h
  have hL : 0 ≤ L := by unfold L; linarith
  have hR : L ≤ R := by unfold L R; linarith
  have h1 : u^2+v^2-2*l^2 ≤ 2*b*L-L^2 := by
    have f := mul_le_mul_of_nonneg_right hb hL
    unfold L at *
    linarith only [f,mul_nonneg (sub_nonneg.mpr hlu) (sub_nonneg.mpr hlv)]
  have h2 : 2*b*L-L^2 ≤ (x+y)/2*R-R^2/4 := by
    have hr : 0 ≤ 2*(x+y)-R-L := by unfold R at *; linarith
    unfold L R at *
    linarith only [mul_le_mul_of_nonneg_right hsmall hL,
      mul_nonneg (sub_nonneg.mpr hR) hr,sq_nonneg (u+v-2*l)]
  unfold R L at h2; unfold L at h1
  linarith only [h1,h2,hP,sq_nonneg (x-y)]

lemma envelope {b w P : ℝ}
    (h : (b+2*w)^2 ≤ 5*P) (hs : 2*b ≤ w → b^2+w^2 ≤ P) :
    b^2+w^2-(max (2*b-w) 0)^2/5 ≤ P := by
  rcases le_total (2*b) w with h1|h1
  · rw [max_eq_right (by linarith : 2*b-w ≤ 0)]
    linarith [hs h1]
  · rw [max_eq_left (by linarith : 0 ≤ 2*b-w)]
    linarith

lemma deficit {b w t T : ℝ} (ht : t ≤ T) :
    (max (2*b-w) 0)^2/5 ≤ (b-t/2)^2+(w-T)^2 := by
  rcases le_total 0 (2*b-w) with h|h
  · rw [max_eq_left h]
    have g : (2*b-w)^2 ≤ (2*b-w+(T-t))^2 :=
      pow_le_pow_left₀ h (by linarith) 2
    linarith only [g,sq_nonneg ((b-t/2)+2*(w-T))]
  · rw [max_eq_right h]
    linarith only [sq_nonneg (b-t/2),sq_nonneg (w-T)]

-- q is the sum of the three prices p_i/t_i.
lemma median {b w t T P p q : ℝ} (ht : 0 < t) (htT : t ≤ T)
    (hp : b^2 ≤ p) (h : b^2+w^2-(max (2*b-w) 0)^2/5 ≤ P)
    (hq : t*P+(T-t)*p ≤ t*T*q) :
    t/2 ≤ t+2*T-2*(b+2*w)+2*q := by
  apply le_of_mul_le_mul_left _ (mul_pos ht (lt_of_lt_of_le ht htT))
  have hd := deficit (b:=b) (w:=w) htT
  linarith only [hq,mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr htT),
    mul_le_mul_of_nonneg_left h ht.le,mul_le_mul_of_nonneg_left hd ht.le,
    mul_nonneg (sub_nonneg.mpr htT) (sq_nonneg (b-t/2))]
#print axioms low
#print axioms envelope
#print axioms deficit
#print axioms median
end Median

namespace Median
set_option maxHeartbeats 2000000
lemma lowGroup {u r p M : ℝ} (hr : 2319/10000 ≤ r)
    (hu : u = 529/500) (hp : (28+14*r)/48*M^2 ≤ u*p)
    (he : 7*r^2+7*r=2) (hr' : 0 ≤ r) :
    1/2-(1-2319/10000)*529/1000 ≤ 1/2-M+p := by
  have h := Ladder.constant he
  have h0 : 0 < 1-r := by linarith [(Ladder.alphaRange hr' he).2]
  have t := congrArg (fun z : ℝ => z*M^2) h
  dsimp at t
  subst u
  have g : 0 ≤ (1-r)*(p-M+(1-r)*529/1000) := by
    linarith only [t,sq_nonneg (M-(1-r)*529/500),
      mul_le_mul_of_nonneg_left hp h0.le]
  have v := nonneg_of_mul_nonneg_right g h0
  linarith

lemma cubic {x : ℝ} (hx : 0 ≤ x) :
    1/270 ≤ (1/2-(1-2319/10000)*529/1000-1/12)*x^3+
      (29/6000)*(1-x)^2*(1+2*x) := by
  have h := mul_nonneg (sq_nonneg (x-4832/10000))
    (show 0 ≤ (1/2-(1-2319/10000)*529/1000-1/12+29/3000)*x+
       9664/10000*(1/2-(1-2319/10000)*529/1000-1/12+29/3000)-29/2000 by linarith)
  linarith only [h,hx]

lemma descend {z y F P L : ℝ} (_hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hy : 0 ≤ y) (hF : F ≤ L) (hshort : (1+z^3)*F ≤ L+z^4/20)
    (hp : L+5*y*F ≤ P) (hf0 : 0 ≤ F) :
    (1+z^3)*F ≤ P+z^4/4-z^6/40-y*z^2+
      max (y*z^2-(z^4/4-z^6/40)) 0 := by
  have h1 := le_max_left (y*z^2-(z^4/4-z^6/40)) (0:ℝ)
  have h2 := le_max_right (y*z^2-(z^4/4-z^6/40)) (0:ℝ)
  by_cases hh : z^3 ≤ 5*y
  · linarith only [mul_le_mul_of_nonneg_right hh hf0,hF,hp,h1]
  have h3 : z^3 ≤ z^2 := by linarith only [mul_le_mul_of_nonneg_right hz1 (sq_nonneg z)]
  have h4 : z^6 ≤ z^4 := by
    linarith only [mul_le_mul_of_nonneg_right (show z^2 ≤ 1 by nlinarith) (show 0 ≤ z^4 by positivity)]
  have h5 : 5*y*z^2 ≤ z^4 := by
    linarith only [mul_le_mul_of_nonneg_right (show 5*y ≤ z^2 by linarith) (sq_nonneg z)]
  have h6 : (1+z^3)*F ≤ L+5*y*F+z^4/20-y*z^2/4 := by
    rcases le_total F (z^2/20) with hl|hl
    · linarith only [hF,mul_le_mul_of_nonneg_left hl (show 0 ≤ z^3-5*y by linarith),
        mul_le_mul_of_nonneg_right h3 (sq_nonneg z)]
    · linarith only [hshort,mul_le_mul_of_nonneg_left hl hy]
  linarith only [h6,hp,h4,h2,h5,show 0 ≤ z^4 by positivity]
#print axioms lowGroup
#print axioms cubic
#print axioms descend
end Median
