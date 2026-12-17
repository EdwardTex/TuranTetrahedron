import Std
namespace Transfer
-- All squared quantities here are on the same denominator as the densities.
theorem convert (rho betaSq : Int) (h : 5*(81*betaSq) ≤ 16*(9*rho)) :
    45*betaSq ≤ 16*rho := by omega

theorem rows (D Fsq tri : Int) (h : 5*Fsq ≤ 16*tri) (caps : tri ≤ 2*D) (hd : 0 ≤ D) :
    5*Fsq ≤ 32*D ∧ 3*Fsq ≤ 40*D := by omega

theorem concentrated (d b betaSq rho : Int)
    (hd : rho ≤ d) (hs : 45*betaSq ≤ 16*rho) (hc : 25*b ≤ 13*d) :
    27*betaSq ≤ 20*(d-b) := by omega

theorem net (d b betaSq rho : Int)
    (hs : 45*betaSq ≤ 16*rho) (hc : 80*(b-(d-rho)) ≤ 117*betaSq) :
    27*betaSq ≤ 20*(d-b) := by omega

#print axioms convert
#print axioms rows
#print axioms concentrated
#print axioms net
end Transfer
