import Std
namespace Local
set_option maxHeartbeats 40000000
set_option maxRecDepth 20000
abbrev I := Fin 4
abbrev B := Fin 2
def W (i : I) : Nat :=
  match i.val with | 0 => 3 | 1 => 3 | 2 => 6 | _ => 12
def L (i j : I) : Nat :=
  match i.val,j.val with
  | 0,0 => 0 | 0,1 => 0 | 0,2 => 2 | 0,_ => 3
  | 1,0 => 2 | 1,1 => 2 | 1,2 => 2 | 1,_ => 5
  | 2,0 => 6 | 2,1 => 5 | 2,2 => 5 | 2,_ => 7
  | _,0 => 9 | _,1 => 8 | _,2 => 9 | _,_ => 9
def price (n h : Nat) : Nat :=
  match n,h with
  | 1,0 => 36 | 2,0 => 30 | 2,1 => 6 | 3,0 => 24 | 3,1 => 4 | _,_ => 0
theorem four : ∀ a b c d h i j k : B,
    h.val+i.val+j.val+k.val < 4 →
    36 ≤ price (1+a.val+c.val) h.val + price (1+b.val+d.val) i.val +
      price (1+a.val+b.val) j.val + price (1+c.val+d.val) k.val := by decide +kernel

def tripleCheck (i j k : I) (a b c h : Nat) : Bool :=
  let m := a+b+c
  let Y := a*b*(L i j+L i k) + a*c*(L j i+L j k) + b*c*(L k i+L k j)
  decide ((a*k.val+b*j.val+c*i.val)*price m h + 6*Y ≤
    6*(m-h)*(W i+W j+W k))
theorem three : ∀ i j k : I, ∀ a b c h : B,
    h.val ≤ a.val+b.val+c.val → tripleCheck i j k a.val b.val c.val h.val := by
  decide +kernel

def term (i r j s : I) : Nat := r.val*L i j+s.val*L j i
def near (x y : I) : Prop := x.val ≤ y.val+1 ∧ y.val ≤ x.val+1
instance (x y : I) : Decidable (near x y) := by unfold near; infer_instance
theorem two : ∀ a b c d : I, near a b → near c d →
    6*(W a+W b+W c+W d) ≤ 72 + term a b c d + term a b d c + term b a c d + term b a d c := by
  decide +kernel
#print axioms four
#print axioms three
#print axioms two
end Local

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
