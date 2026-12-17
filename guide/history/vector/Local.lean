import Std
namespace VectorPay
set_option maxHeartbeats 40000000
set_option maxRecDepth 20000
abbrev Bit := Fin 2
-- endpoints a,b form one marked pair, c,d the other; a is least.
-- i,j,k,l indicate ac,ad,bc,bd. r,s indicate b<c and b<d.
def cost (n w h : Nat) : Nat :=
  match n,h with
  | 0,0 => 6 | 0,_ => 0
  | 1,0 => 4+2*w | 1,_ => 2*w
  | _,0 => 2+2*w | _,_ => w
def good (r s i j k l a b c d : Nat) : Bool :=
  decide (a+b+c+d < 4 →
    6 ≤ cost (i+k) (i+r*k) c + cost (j+l) (j+s*l) d +
      cost (i+j) 0 a + cost (k+l) ((1-r)*k+(1-s)*l) b)
theorem matching : ∀ r s i j k l a b c d : Bit,
    good r.val s.val i.val j.val k.val l.val a.val b.val c.val d.val := by
  decide +kernel
#print axioms matching

-- Rates P,Q in tenths. The rectangle is cut by P+Q ≤ 1.5.
def ok (a b c h P Q : Nat) : Bool :=
  let Z2 := 2*(a+b+c-h)-a*c-2*b*c
  decide (h ≤ a+b+c →
    a*cost (b+c) (b+c) h * P +
    (b*cost (a+c) a h + c*cost (a+b) 0 h)*Q ≤ 30*Z2)
theorem triple : ∀ a b c h : Bit,
    ok a.val b.val c.val h.val 10 5 ∧ ok a.val b.val c.val h.val 8 7 := by
  decide +kernel
#print axioms triple
end VectorPay
