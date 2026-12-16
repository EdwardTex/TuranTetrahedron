import Std
namespace Cap
set_option maxHeartbeats 6000000
-- In the order xy, xz, yz, encode none, forward full, forward
-- variable, reverse full, reverse variable by 0,1,2,3,4.
def codes := [0,1,2,3,4]
def charge (a b : Nat) := (a == 1 && b == 2) || (a == 2 && b == 1)
def rev (a : Nat) := [0,3,4,1,2][a]?.getD 0
def source (a b c : Nat) :=
  (a == 1 && b == 1) || (a == 3 && c == 1) || (b == 3 && c == 3)
theorem disjoint : (codes.all fun a => codes.all fun b => codes.all fun c =>
    let n := (charge a b).toNat + (charge (rev a) c).toNat + (charge (rev b) (rev c)).toNat
    n == 0 || (n == 1 && !source a b c)) = true := by decide +kernel

-- If two columns select distinct neutral rows the mixed difference is 2.
def bits := [0,1]
theorem cross : (bits.all fun a => bits.all fun b => bits.all fun c => bits.all fun d =>
    !(a == 1 && d == 1 && a+c ≤ 1 && b+d ≤ 1) || a+d == b+c+2) = true := by
  decide +kernel

-- Zero mixed differences prevent two different coordinates from changing
-- a bit. Here two rows at a fixed pair of column values are compared.
theorem flat : (bits.all fun a => bits.all fun b => bits.all fun c => bits.all fun d =>
    a+d != b+c || a == b || (a == c && b == d)) = true := by decide +kernel
end Cap
#print axioms Cap.disjoint
#print axioms Cap.cross
#print axioms Cap.flat
