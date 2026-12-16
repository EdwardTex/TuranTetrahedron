import Bridge
namespace Loom.Ridge
abbrev T := Fin 9
abbrev Dir := Fin 3
def m (i : T) : Nat := (#[635502,636077,840378,922486,936882,1177102,1271181,1273234,1460124] : Array Nat)[i.val]!
def p (i : T) : Nat := if i.val % 3 = 2 then 1 else 0
def den := numbers "20 465808728 47419744680"
def unit := numbers "30 18 3 45 0 0 0 0 0 19408697 8822135 2504348 2961 69795 1370160 2675922480 0 0 1975822695 31362265 64070 9293130 23631102 16739298 309342227040 0 0"
def coord := numbers "4 1 1 1 -2 1 -2 -2 -2 0 5 1 -3 -2 1 2 -2 -2 0 0 8 6 9 -7 -9 -6 -1 0 0 0 2 -1 -1 1 -2 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 24 9 11 3 -12 5 -12 -12 -16 0 33 11 -21 -12 5 12 -12 -16 0 0 62 24 39 -25 -39 -24 17 0 0 0 1384 79 -1297 -79 -1384 505 0 0 0 0 217 -199 -217 0 -137 0 0 0 0 0 47 0 0 16 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 24 3 5 9 -12 5 -12 -12 -10 0 189 19 -105 -84 19 84 -84 -38 0 0 3916 462 1617 1081 -1617 -462 1807 0 0 0 258 13 -143 -13 -258 59 0 0 0 0 140 -121 -140 0 -89 0 0 0 0 0 149 0 0 61 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0"
def u (d : Dir) (i : T) : Int := unit[d.val*9+i.val]!
def v (d : Dir) (i j : T) : Int := coord[d.val*81+i.val*9+j.val]!
def g (d : Dir) (i j : T) : Int := ∑ k : T, u d k * v d k i * v d k j
def e (d : Dir) : Int := den[d.val]!
def dir (d : Dir) : Int := if d = 1 then -1 else if d = 2 then 1 else 0
def pop (j : Nat) : Nat := (j &&& 1) + (j >>> 1 &&& 1) + (j >>> 2 &&& 1)
def first (s : V) := pop s.val
def second (s : V) := pop (s.val >>> 3)
def score (d : Dir) (s : V) : Int :=
   (6+dir d)*(first s:Int)+(6-dir d)*(second s:Int)
def target (d : Dir) (i j : T) (s : V) : Int :=
   60-3*score d s + (if d = 0 then -12*(p i:Int)*p j else 2*((p i:Int)+p j))
theorem matrix : ∀ (d : Dir) (i j : T) (s : V), m i &&& m j &&& pairs s = 0 →
    g d i j ≤ e d * target d i j s := by native_decide
theorem coeff : ∀ d : Dir, 0 < e d ∧ ∀ k : T, 0 ≤ u d k := by native_decide
theorem exhaust : ∀ i : N, loss i = 0 → ∃ j : T, m j = tag i := by native_decide
theorem rule : ∀ i : T, gap (m i) = 0 ∧ w0 (m i) + p i = 5 ∧
    w1 (m i) + p i = 5 ∧ mix (m i) = 5 + p i := by native_decide
theorem caps : ∀ (d : Dir) (s : V), score d s ≤ 36 := by native_decide
#print axioms matrix
#print axioms exhaust
#print axioms rule
end Loom.Ridge
