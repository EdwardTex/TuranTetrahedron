import Std
namespace Inside
set_option maxHeartbeats 20000000
abbrev B := Fin 2
-- A pair has cost k, the number of missing links in the two covers.
def charge (s t u k : Nat) : Nat :=
  if s*t == 1 then 2*(k-1)*(1-u)
  else if s+t == 1 then k*(1+u) else k
theorem cover : ∀ s t u a b c d e f h : B,
    s.val*t.val ≤ a.val+d.val → s.val*u.val ≤ b.val+e.val → t.val*u.val ≤ c.val+f.val →
    h.val ≤ a.val+b.val+c.val → h.val ≤ d.val+e.val+f.val →
    2*h.val ≤ 2*s.val*t.val*u.val*h.val +
      charge s.val t.val u.val (a.val+d.val) +
      charge s.val u.val t.val (b.val+e.val) +
      charge t.val u.val s.val (c.val+f.val) := by
  decide +kernel
#print axioms cover
end Inside
