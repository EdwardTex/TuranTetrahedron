import Std
namespace ValveExamples
set_option maxHeartbeats 8000000
set_option maxRecDepth 3000

structure Rule where
  n : Nat
  steps : List Nat

def small : Rule := ⟨15,[1,2,6,7,12]⟩
def big : Rule := ⟨21,[1,2,6,12,14,16,18]⟩

def Rule.v (g : Rule) := List.range g.n
def Rule.arc (g : Rule) (x y : Nat) :=
  g.steps.contains ((g.n + y - x) % g.n)
def Rule.move (g : Rule) (x : Nat) := (x+1)%g.n
def Rule.one (g : Rule) (x y z : Nat) :=
  g.arc x y && !(g.v.any fun u => g.arc u x && g.arc y u && g.arc z u)

def Rule.face (g : Rule) (x y z : Nat) :=
  let deg := fun i j k => (g.arc i j).toNat + (g.arc i k).toNat
  let a := deg x y z
  let b := deg y z x
  let c := deg z x y
  if a+b+c == 1 then
    g.one x y z || g.one x z y || g.one y x z ||
    g.one y z x || g.one z x y || g.one z y x
  else a+b+c ≥ 2 && a ≤ 1 && b ≤ 1 && c ≤ 1

def Rule.triples (g : Rule) :=
  g.v.flatMap fun y => (g.v.filter fun z => 0 < y && y < z && g.face 0 y z).map (y, ·)

def Rule.test (g : Rule) :=
  (g.v.all fun x =>
    !(g.arc x x) && 3 * (g.v.filter (g.arc x)).length == g.n &&
    3 * (g.v.filter fun y => g.arc y x).length == g.n &&
    g.v.all fun y =>
      (g.arc x y == g.arc (g.move x) (g.move y)) &&
      !(g.arc x y && g.arc y x)) &&
  g.triples.all fun (y,z) => g.v.all fun u =>
    u ≤ z || !(g.face 0 y u && g.face 0 z u && g.face y z u)

def Rule.single (g : Rule) (x y : Nat) :=
  g.arc x y && !(g.arc 0 x || g.arc 0 y || g.arc x 0 || g.arc y 0) && g.face 0 x y
def Rule.kept (g : Rule) :=
  g.v.flatMap fun x => (g.v.filter (g.single x)).map (x, ·)

theorem example15 : small.test = true ∧ small.triples.length = 51 ∧
    small.kept = [(5,11),(10,11)] := by decide +kernel
theorem example21 : big.test = true ∧ big.triples.length = 97 ∧
    big.kept = [(4,10),(8,10),(10,11)] := by decide +kernel

#print axioms example15
#print axioms example21
end ValveExamples

namespace ValveExamples
-- Branch only on larger vertices nonadjacent to the most recent choice.
def Rule.extend (g : Rule) : Nat → List Nat → Bool → Bool
  | 0, _, outside => !outside
  | k+1, xs, outside => xs.all fun x =>
      g.extend k (xs.filter fun y => x < y && !(g.face 0 x y))
        (outside || !g.steps.contains x)

def Rule.unique (g : Rule) :=
  g.steps.length == g.n/3 && g.steps.all (fun x =>
    x > 0 && x < g.n && g.steps.all fun y => x ≥ y || !(g.face 0 x y)) &&
    g.extend (g.n/3) (g.v.drop 1) false

set_option maxHeartbeats 16000000
theorem max15 : small.unique = true := by decide +kernel
theorem max21 : big.unique = true := by decide +kernel
#print axioms max15
#print axioms max21
end ValveExamples

namespace ValveExamples
set_option maxHeartbeats 30000000
set_option maxRecDepth 6000

def Rule.table (g : Rule) (i j k : Nat) :=
  if i == j then g.arc i k else if j == k then g.arc j i
  else if i == k then g.arc i j else g.face i j k

def Rule.count (g : Rule) (f : Nat → Nat) : Nat :=
  (g.v.map fun i => (g.v.map fun j =>
    if i < j then (g.v.filter fun k =>
      j < k && g.table (f i) (f j) (f k)).length else 0).sum).sum

def Rule.more (g : Rule) (i : Nat) : Nat → List Nat → Bool
  | 0, _ => true
  | k+1, xs => if xs.length ≤ k then false else
     xs.any fun x => g.more i k (xs.filter fun y =>
        x < y && !(g.face 0 x y && g.face i x y))

def Rule.tight (g : Rule) :=
  (g.v.drop 1).all fun i =>
    let xs := (g.v.drop 1).filter (· != i)
    let n := (xs.filter (g.face 0 i)).length
    !(g.more i (n+1) xs)

def Rule.code (g : Rule) (x y : Nat) :=
  if x == y then 0 else (g.v.filter fun z =>
    z != x && z != y && g.face x y z).length

def Rule.witness (g : Rule) (b c d : Nat) : Bool :=
  4*(g.n/3)+2*(g.code 0 b+g.code c d) ==
    2+2*(g.code 0 c+g.code 0 d+g.code b c+g.code b d)

theorem update15 : small.count (fun i => if i == 6 then 0 else if i == 8 then 2 else i) = 256 ∧
    small.witness 2 6 8 = true := by decide +kernel
theorem update21 : big.count (fun i => if i == 4 then 0 else if i == 5 then 1 else i) = 680 ∧
    big.witness 1 4 5 = true := by decide +kernel
theorem tight15 : small.tight = true := by decide +kernel
theorem tight21 : big.tight = true := by decide +kernel
#print axioms update15
#print axioms update21
#print axioms tight15
#print axioms tight21
end ValveExamples
