import Std
namespace ValvePrice

-- Three cyclic pair labels (blank, forward, backward).
def cell (a c : Nat) (u v : Int) : Int :=
  if a == 1 && c == 2 then -2
  else if a == 0 && c == 0 then u - v
  else 1
def permit (a b c : Nat) (u v w : Int) : Bool :=
  let total := (a != 0).toNat + (b != 0).toNat + (c != 0).toNat
  total > 0 && !(a == 1 && c == 2 || b == 1 && a == 2 || c == 1 && b == 2) &&
    (total != 1 ||
      (if a != 0 then w-v ≥ 1 else if b != 0 then u-w ≥ 1 else v-u ≥ 1))

def check (a b c : Nat) (u v w : Int) : Bool :=
  let s := cell a c u w + cell b a v u + cell c b w v
  0 ≤ s && (!permit a b c u v w || 3 ≤ s)

def all3 (p : Nat → Bool) : Bool := p 0 && p 1 && p 2
def allI (p : Int → Bool) : Bool := p (-1) && p 0 && p 1

set_option maxHeartbeats 4000000
theorem localPrice :
    (all3 fun a => all3 fun b => all3 fun c =>
     allI fun u => allI fun v => allI fun w => check a b c u v w) = true := by
  decide +kernel

-- Omitted pair types in the common-extension test pay for the joint loss.
theorem majority :
    ((List.range 4).all fun r => (List.range (4-r)).all fun m =>
      3*r + m ≤ 3 + 6*(m == 0 && r ≥ 2).toNat + 2*m*r) = true := by
  decide +kernel
#print axioms localPrice
#print axioms majority
end ValvePrice
