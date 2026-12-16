import Nine
namespace Nine
set_option maxHeartbeats 80000000
set_option maxRecDepth 16000

def choice (a : Nat) : List Nat :=
  if a = 0 then [1,3,4,8] else if a = 2 then [3,4,7] else [3,4,7,8]

def changed (i j k : Nat) : Bool := Id.run do
  if i == j || i == k || j == k then return false
  let t := [i,j,k]
  if t.contains 5 then
    for a in [0,2,6] do
      if t.contains a then
        return (choice a).contains (i+j+k-5-a)
  return H s5 i j k

def result : T := V.map fun i => V.map fun j =>
  V.foldl (fun r k => if changed i j k then r ||| (1 <<< k) else r) 0

theorem escape : legal result && total6 result == 6*53 &&
    ([0,2,6].all fun a => V.all fun k => H result 5 a k == (choice a).contains k) &&
    (V.all fun i => V.all fun j => V.all fun k =>
      let t := [i,j,k]
      H result i j k == H s5 i j k ||
      (t.contains 5 && ([0,2,6].any fun a => t.contains a))) := by decide +kernel
#print axioms escape
end Nine
