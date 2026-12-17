import Std
namespace Sheet

-- Shared denominator n for the rational samples q and epsilon.
theorem combine (q e n : Int) (hn : n > 0) (he : e ≥ 0)
    (h7 : 10^15*q + 750000000000*e ≤ 557460039553457*n)
    (h8 : 10^6*q ≤ 511667*n + 7022360000*e) :
    10^12*q < 557460034663*n := by omega

theorem leakage (q e n : Int) (hn : n > 0) (hq : 1000*q ≥ 557*n)
    (h8 : 10^6*q ≤ 511667*n + 7022360000*e) :
    100000000*e > 645*n := by omega

theorem upperSeven : (7878825259036592932862489919918995153 : Int)*10^15 <
    557460039553457*14133435044685510899641010156715512190 := by decide

def limit (k : Int) := 56*511667 + 56*877795000*k
theorem exterior : (198645187048:Int) ≤ limit 8 ∧ 198645187048 ≤ limit 7 ∧
    28447613776 ≤ limit 6 ∧ 43442866794 ≤ limit 5 ∧ 36133588994 ≤ limit 4 ∧
    32780494356 ≤ limit 3 ∧ 34581408094 ≤ limit 2 ∧ 49185153954 ≤ limit 1 := by
  unfold limit
  decide
theorem inside : (286533402542281697188432 : Int)*10^6 ≤
    511667*560000000000000000000000 := by decide

theorem graph (e c t : Int) (hs : e*(2*e-c*c) ≤ c*t)
    (h1 : e ≤ c*c) (h2 : c*c ≤ 2*e) :
    (2*e-c*c)*(2*e-c*c) ≤ c*t :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega) (by omega)) hs

theorem pure (p n y b : Int)
    (h : 3000000*p ≤ 1670289*n+200000*(3*y-b)) (ht : 3*y ≤ b) :
    1000000*p ≤ 556763*n := by omega

#print axioms combine
#print axioms graph
end Sheet
