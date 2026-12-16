import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Charge

theorem large (m D old heavy gain got : ℤ)
    (hd : 1 ≤ D) (hm : 60*D ≤ m)
    (h : heavy ≤ old) (hg : -2*D < gain)
    (hi : m*old - 2 + gain ≤ got + (11*(D+1)+2*D))
    (hc : got ≤ m*heavy) :
    heavy = old ∧ m*heavy - got ≤ 28*D := by
  have hl : heavy = old := by
    by_contra he
    have hh : 1 ≤ old-heavy := by omega
    nlinarith [mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ old-heavy-1 by omega)]
  exact ⟨hl, by rw [hl]; omega⟩

theorem common (m D : ℤ) (hd : 1 ≤ D) (hm : 60*D ≤ m) :
    2*(28*D)+3 < m := by omega

theorem earn (m r : ℤ) :
    (693*m^3 + 3*(-12)*m*r^2 + 42*r^3 - 3*33*m^2)
      - (693*m^3-3*33*m^2) = 6*(r^2*(7*r-6*m)) := by ring

theorem ticket (a D : ℤ) (t : ℤ) (ht : t = 0 ∨ t = 1) :
    2*D*a - a*(a-1) - 2*a*t ≤ D*(D+1-2*t) := by
  have aux (s : ℤ) : 0 ≤ s*(s-1) := by
    rcases le_or_gt s 0 with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg (by omega) (by omega)
  rcases ht with h|h <;> subst t <;> nlinarith [aux (a-D), aux (a-D+1)]

#print axioms large
#print axioms common
#print axioms earn
#print axioms ticket
end Charge

namespace Charge
-- Both paid and free target pairs may be chosen.  The free pairs form
-- a triangle-free graph, and a pair with no eligible endpoint is free.
theorem noThree (uv vw uw : Prop)
    (tri : ¬(uv ∧ vw ∧ uw)) (p : uv) (q : vw) (r : uw) : False :=
  tri ⟨p,q,r⟩

theorem oneExtra (ac bc ab : Prop)
    (tri : ¬(ac ∧ bc ∧ ab)) (h : bc) : ¬ac ∨ ¬ab := by
  by_cases q : ac
  · exact Or.inr (fun p => tri ⟨q,h,p⟩)
  · exact Or.inl q

theorem charge (a b D d s t : ℤ)
    (hs : s = 0 ∨ s = 1) (ht : t = 0 ∨ t = 1)
    (hD : 0 < D) (hd : 0 < d) :
    D*d*(2*(a+b+s+t)-4-(D+d-2)) ≤
    d*(a*(a-1)+2*a*s) + D*(b*(b-1)+2*b*t) := by
  linarith only [mul_le_mul_of_nonneg_left (ticket a D s hs) (le_of_lt hd),
    mul_le_mul_of_nonneg_left (ticket b d t ht) (le_of_lt hD)]

theorem badRows (gain residual D bad hits : ℤ)
    (cover : gain ≤ residual - 2*D*bad + hits)
    (count : hits ≤ 2*D*bad) (good : residual ≤ 0) : gain ≤ 0 := by omega

#print axioms noThree
#print axioms oneExtra
#print axioms charge
#print axioms badRows
end Charge
