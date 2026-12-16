import Std
namespace Marked

def v := List.range 11
def row := #[42,1925,234,981,1000,917,1372,1086,1402,1082,1986]
def h (i j k : Nat) := row[(j+11-i)%11]!.testBit ((k+11-i)%11)
def pairs := v.flatMap fun i => (v.filter (i ≤ ·)).map fun j => (i,j)
def faces := pairs.flatMap fun (i,j) =>
  (v.filter fun k => j ≤ k && h i j k).map fun k => (i,j,k)
def hit (i j : Nat) (t : Nat × Nat × Nat) : Bool :=
  let (x,y,z) := t
  (i==x && j==y) || (i==x && j==z) || (i==y && j==z)

structure Alt where
  gain : List Nat
  loss : List Nat
  single : Nat
  deriving Inhabited
structure Edge where
  i : Nat
  j : Nat
  goods : List Alt
  pay : List Nat
  deriving Inhabited

def alternatives (i j : Nat) : List Alt := Id.run do
  let loop := fun k => h i k k && h j k k
  let ban := (v.map fun k => v.foldl (fun a t =>
    if k != t && h i k t && h j k t then a ||| (1 <<< t) else a) 0).toArray
  let mut out := []
  for s in [1:2048] do
    let members := v.filter s.testBit
    let denied := members.foldl (fun a k => a ||| ban[k]!) 0
    if s &&& denied == 0 && s ||| denied == 2047 then
      let extra := members.filter (fun k => !h i j k)
      if !extra.isEmpty then
        let loss := v.filter fun k => h i j k && !s.testBit k
        out := ⟨extra.filter fun k => !loop k, loss, (extra.filter loop).length⟩ :: out
  return out

def edges : List Edge := pairs.map fun (i,j) =>
  ⟨i,j,alternatives i j, (faces.zipIdx.filter (fun t => hit i j t.1)).map Prod.snd⟩

abbrev Weights := Array Nat
def weight (x : Nat) : Weights := (v.map fun i => (x >>> (2*i)) &&& 3).toArray
def repeated (b : Nat) := 18-3*b
def price (b : Nat) (w : Weights) (t : Nat × Nat × Nat) : Nat :=
  let (i,j,k) := t
  if i == j || j == k then 3*w[i]!*w[k]!*(w[j]!-1) * repeated b
  else 72*w[i]!*w[j]!*w[k]!

-- Normalized by 1944/m^3. b is the quadratic Bernstein index for 3/m.
def request (b : Nat) (w : Weights) (e : Edge) : Nat := Id.run do
  let i := e.i
  let j := e.j
  let same := i == j
  let p := if same then 3*w[i]!*(w[i]!-1)/2 else 2*w[i]!*w[j]!
  if p == 0 then return 0
  let loop := 6*(3*b - (if same then b*(b-1) else 0))
  let unit := fun k =>
    let r := if same then
               if k == i then 6*((18+2*b*(b-1))-9*b) else 2*repeated b
             else if k == i || k == j then 3*repeated b else 36
    (3-w[k]!)*r
  let mut best := 0
  for a in e.goods do
    let x := a.gain.foldl (fun s k => s + unit k) (loop * a.single)
    let y := a.loss.foldl (fun s k => s + unit k) 0
    best := max best (x-y)
  return best*p

abbrev Req := Nat × List Nat
def incidence (rs : List Req) : Weights := Id.run do
  let mut counts := Array.replicate 132 0
  for (_,f) in rs do
    for k in f do counts := counts.set! k (counts[k]!+1)
  return counts

-- Exclude or include a pair. If its private faces already cover its
-- request, excluding it dominates. In the include branch pay each old
-- face once and set its remaining price to zero.
def branches : Nat → List Req → Weights → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | _+1, [], _, _, _ => true
  | fuel+1, a::tail, c, total, budget => Id.run do
    if total ≤ budget then return true
    let rs := a::tail
    let cnt := incidence rs
    let mut prev := []
    for r in rs do
      let free := r.2.foldl (fun s k => if cnt[k]! == 1 then s+c[k]! else s) 0
      if r.1 ≤ free then
        return branches fuel (prev ++ rs.drop (prev.length+1)) c (total-r.1) budget
      prev := r :: prev
    let cash := a.2.foldl (fun s k => s+c[k]!) budget
    if cash < a.1 then return false
    if !branches fuel tail c (total-a.1) budget then return false
    let c' := a.2.foldl (fun u k => u.set! k 0) c
    return branches fuel tail c' (total-a.1) (cash-a.1)

def check (b : Nat) (w : Weights) : Bool := Id.run do
  let mut rs := []
  let mut total := 0
  for e in edges do
    let d := request b w e
    if d != 0 then
      rs := (d,e.pay)::rs
      total := total + d
  if total == 0 then return true
  let c := (faces.map (price b w)).toArray
  return branches 67 rs c total 0

def leader (x : Nat) : Bool := Id.run do
  for k in [1:11] do
    let y := ((x <<< (2*k)) &&& 4194303) ||| (x >>> (22-2*k))
    if x < y then return false
  return true

def piece (p : Nat) : Bool := Id.run do
  for i in [0:131072] do
    let x := 32*i+p
    if leader x then
      let w := weight x
      for b in [0:3] do
        if !check b w then return false
  return true

def run (n : Nat) : Bool :=
  let jobs := (List.range n).map fun p => Task.spawn (fun _ => piece p)
  jobs.all fun t => t.get

end Marked
