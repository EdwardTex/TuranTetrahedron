import Std
namespace Pentagon
set_option maxHeartbeats 40000000
set_option maxRecDepth 8192
def v := List.range 7
-- Canonical decimal triples, written without an initial zero.
def before := [12,15,16,23,26,34,36,45,46,56,123,124,125,134,135,136,146,245,246,256,345,356]
def after := 24 :: 236 :: before.erase 26
def edge (f : List Nat) (a b c : Nat) :=
  let l := min a (min b c)
  let h := max a (max b c)
  f.contains (100*l+10*(a+b+c-l-h)+h)
def legal (f : List Nat) :=
  v.all fun i => v.all fun j => i >= j || v.all fun k => j >= k ||
    v.all fun l => k >= l ||
      !(edge f i j k && edge f i j l && edge f i k l && edge f j k l)
def optimalPair (a b : Nat) :=
  let others := v.filter (fun z => z != a && z != b)
  let count := (others.filter (edge before a b)).length
  (List.range 128).all fun s =>
    let neighbors := others.filter s.testBit
    neighbors.length ≤ count || neighbors.any fun x =>
      neighbors.any fun y => x < y && edge before a x y && edge before b x y
def pentagon :=
  [1,2,3,4,5].all fun i => [1,2,3,4,5].all fun j =>
    i >= j || (edge before 0 i j == (j == i+1 || (i == 1 && j == 5)))
theorem seven : (legal before && pentagon && before.length == 22 && before.eraseDups == before &&
    (v.all fun a => v.all fun b => a >= b || optimalPair a b) &&
    legal after && after.length == 23 && after.eraseDups == after) = true := by decide +kernel
#print axioms seven
end Pentagon
