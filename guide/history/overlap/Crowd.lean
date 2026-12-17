import Std
namespace Crowd
-- A triple on five points is coded by the omitted pair, lexicographic order.
def bad (k : Nat) : Nat := if k == 1 || k == 2 then 1 else 0
abbrev B := Fin 2
def check (a b c d e f g h i j : Nat) : Prop :=
  let p := a+b+c+d
  let q := a+e+f+g
  let r := b+e+h+i
  let s := c+f+h+j
  let t := d+g+i+j
  p ≤ 3 → q ≤ 3 → r ≤ 3 → s ≤ 3 → t ≤ 3 →
  a+b+c+d+e+f+g+h+i+j ≤ 6+bad p+bad q+bad r+bad s+bad t
set_option maxHeartbeats 60000000
set_option maxRecDepth 30000
theorem five : ∀ a b c d e f g h i j : B, check a b c d e f g h i j := by
  unfold check
  decide +kernel

-- For three extension sets, an occupied square is missing at one endpoint.
theorem unionCost : ∀ a b c i j k : B, a.val ≤ i.val+j.val →
    b.val ≤ i.val+k.val → c.val ≤ j.val+k.val →
    a.val+b.val+c.val ≤ i.val+j.val+k.val+a.val*b.val+a.val*c.val+b.val*c.val := by
  decide +kernel

-- Triple intersection empty. Intersection masses add within each extension.
theorem noCommon : ∀ a b c : B, a.val*b.val*c.val = 0 →
    a.val*b.val+a.val*c.val ≤ a.val := by
  decide +kernel
#print axioms five
#print axioms unionCost
#print axioms noCommon
end Crowd
