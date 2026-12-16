import Std
namespace Pentagon

-- A chordless 5-cycle through the smallest vertex x has two nonadjacent
-- neighbors y,z of x. Its two other vertices must be adjacent and must
-- distinguish y,z in opposite ways.
def noCycle (n : Nat) (adj : Array Nat) : Bool :=
  let all := List.range n
  all.all fun x =>
    let vx := adj[x]!
    let rest := (2^n-1) ^^^ (2^(x+1)-1)
    let out := rest &&& (vx ^^^ (2^n-1))
    let near := rest &&& vx
    all.all fun y => !near.testBit y || all.all fun z =>
      if z ≤ y || !near.testBit z || adj[y]!.testBit z then true
      else
        let split := out &&& (adj[y]! ^^^ adj[z]!)
        let a := split &&& adj[y]!
        let b := split &&& adj[z]!
        a == 0 || b == 0 || all.all fun v =>
          !a.testBit v || adj[v]! &&& b == 0

def check (n : Nat) (links : List Nat) : Bool :=
  links.length == n && links.all fun g =>
    noCycle n (((List.range n).map fun v => (g >>> (n*v)) &&& (2^n-1)).toArray)

-- The induced cycle itself must fail the test.
theorem detects : noCycle 5 #[18,5,10,20,9] = false := by decide +kernel
end Pentagon
