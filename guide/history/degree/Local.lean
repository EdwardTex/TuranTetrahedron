import Std
namespace Charge
set_option maxHeartbeats 40000000
set_option maxRecDepth 20000
abbrev Bit := Fin 2
-- endpoints a,b form one marked pair, c,d the other; a is least.
-- i,j,k,l indicate ac,ad,bc,bd. r,s indicate b<c and b<d.
def cost (n w h : Nat) : Nat :=
  match n,h with
  | 0,0 => 8 | 0,_ => 0
  | 1,0 => 6+2*w | 1,_ => 2*w
  | _,0 => 4+2*w | _,_ => w
def good (r s i j k l a b c d : Nat) : Bool :=
  decide (a+b+c+d < 4 →
    8 ≤ cost (i+k) (i+r*k) c + cost (j+l) (j+s*l) d +
      cost (i+j) 0 a + cost (k+l) ((1-r)*k+(1-s)*l) b)
theorem matching : ∀ r s i j k l a b c d : Bit,
    good r.val s.val i.val j.val k.val l.val a.val b.val c.val d.val := by
  decide +kernel
#print axioms matching
end Charge

namespace Charge
set_option maxHeartbeats 40000000
set_option maxRecDepth 20000
-- x<y<z, codes for xy,xz,yz. 0 absent, 1 low, 2 high.
-- Score units 1/54. Small y means y degree at most M*a/2.
def present (i : Nat) : Nat := if i == 0 then 0 else 1
def test (i j k h small : Nat) : Bool :=
  let a := present i
  let b := present j
  let c := present k
  let Z2 := 2*(a+b+c-h)-a*c-2*b*c
  let mixed := i == 2 || j == 2 || k == 2
  let first := if i == 2 then 36 else if mixed && small == 0 then 4 else 54
  let later := fun t => if t == 2 then (if small == 1 then 18 else 36)
                      else if mixed then 4 else 32
  decide (h ≤ a+b+c → (i+j+k ≠ 3 ∨ a+b+c ≠ 3 ∨ h ≠ 0) →
    a*cost (b+c) (b+c) h * first +
    b*cost (a+c) a h * later j +
    c*cost (a+b) 0 h * later k ≤ 216*Z2)
theorem localBound : ∀ i j k : Fin 3, ∀ h s : Bit, test i.val j.val k.val h.val s.val := by
  decide +kernel
#print axioms localBound
end Charge
