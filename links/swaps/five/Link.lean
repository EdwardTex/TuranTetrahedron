import Cells

namespace Link
open Rank Cells
abbrev Pattern := Nat × Nat -- membership mask, subset weight
structure Domain where
  ids : List Nat
  choices : List Pattern
  floor : Option (Nat × Nat)
deriving Inhabited

def pos (l i j k : Nat) := if l == 0 then id3 i j k else id3 k i j
def domains (a : Array Nat) : List Domain := Id.run do
  let mut out := []
  let n := a.toList.sum
  let w := (List.range 32).map fun m => (m, (d.map fun i => if m.testBit i then a[i]! else 0).sum)
  let paired := w.flatMap fun (x,t) => w.filterMap fun (y,u) =>
    if t == u then some (x+32*y,t) else none
  for l in [0,1] do
    for i in d do
      let rows := w.filter fun (x,t) => !(x.testBit i) && a[i]! ≤ t && 2*t ≤ n
      out := {ids := d.map (pos l i i), choices := rows, floor := none} :: out
  for i in d do
    for j in d do
      if i < j then
        for l in [0,1] do
          let pair := d.map (pos l i j) ++ d.map (pos l j i)
          out := {ids := pair, choices := paired, floor := some (5*l+i,5*l+j)} :: out
      out := {ids := d.map (fun k => id3 i k j), choices := w, floor := some (i,5+j)} :: out
  return out.reverse

abbrev Slice := List Nat × List (List Nat × Nat)
def slices (c : Cone) : List Slice := Id.run do
  let mut out := []
  let pairs := d.flatMap fun j => d.map fun k => (j,k)
  let mut tests := []
  for u in c do
    for v in c do
      if u ≤ v then
        let z := pairs.map fun (j,k) => 9*(u[j]!*v[k]!+u[k]!*v[j]!)
        tests := (z,8*u.sum*v.sum) :: tests
  for i in d do
    for f in [fun j k => id3 i j k,fun j k => id3 j i k,fun j k => id3 j k i] do
      out := (pairs.map (fun (j,k) => f j k),tests) :: out
  return out

def orders (a : Array Nat) : List Nat :=
  let val := fun t =>
    let i := t/25
    let j := t/5%5
    let k := t%5
    (a[i]!+1)*(a[j]!+1)*(a[k]!+1)*(if i == j || j == k then 20 else if i == k then 7 else 3)
  (List.range 125).mergeSort fun x y => val x ≥ val y

def permutations : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (permutations k).flatMap fun p =>
    (List.range (k+1)).map fun i => p.take i ++ [k] ++ p.drop i

abbrev Lex := List (Nat × Nat)
def symmetry (o : List Nat) (a : Array Nat) : List Lex := Id.run do
  let mut out := []
  for p in permutations 5 do
    if !(d.all fun i => a[i]! == a[p[i]!]!) then continue
    for b in [true,false] do
      let r := o.filterMap fun t =>
        let i := p[t/25]!
        let j := p[t/5%5]!
        let k := p[t%5]!
        let u := if b then id3 i j k else id3 k j i
        if t == u then none else some (t,u)
      if !r.isEmpty then out := r :: out
  return out

structure Job where
  c : Cone
  o : List Nat
  lex : List Lex
  dom : List Domain
  rows : List Slice

def setup (c : Cone) : Job :=
  let a := (d.map fun i => (c.map fun p => p[i]!).sum).toArray
  let o := orders a
  ⟨c,o,symmetry o a,domains a,slices c⟩

def narrow (job : Job) (x : State) : Option State := do
  let mut y := x
  for r in job.lex do
    for (i,j) in r do
      if y[i]! == 0 || y[j]! == 0 then break
      if y[i]! != y[j]! then
        guard (y[i]! < y[j]!)
        break
  for b in blocks do
    let mut free := 0
    let mut idx := 0
    for i in b do
      if y[i]! == 1 then
        free := 2
        break
      if y[i]! == 0 then
        free := free + 1
        idx := i
    guard (free != 0)
    if free == 1 then y := y.set! idx 1
  let mut diag := #[]
  for h in job.dom do
    let lower := match h.floor with
      | none => 0
      | some (i,j) => max diag[i]! diag[j]!
    let mut one := 0
    let mut absent := 0
    let mut bit := 1
    for i in h.ids do
      if y[i]! == 1 then absent := absent + bit
      if y[i]! == 2 then one := one + bit
      bit := bit*2
    let mut both := bit-1
    let mut either := 0
    let mut least := 0
    for (m,v) in h.choices do
      if v ≥ lower && (m &&& one) == one && (m &&& absent) == 0 then
        if both == bit-1 && either == 0 then least := v else least := min least v
        both := both &&& m
        either := either ||| m
        if h.floor.isSome && both == one && either+absent == bit-1 then break
    guard (both ≤ either)
    if h.floor.isNone then diag := diag.push least
    if both != one || either+absent != bit-1 then
      bit := 1
      for i in h.ids do
        if (bit &&& both) != 0 then y := y.set! i 2
        if (bit &&& either) == 0 then y := y.set! i 1
        bit := bit * 2
  for (ids,tests) in job.rows do
    let mut forced := 0
    let mut valid := false
    for (v,bound) in tests do
      let mut cost := 0
      for i in ids, w in v do
        if y[i]! == 1 then cost := cost + w
      if cost ≥ bound then continue
      let mut must := 0
      let mut bit := 1
      for i in ids, w in v do
        if y[i]! == 0 && cost+w ≥ bound then must := must + bit
        bit := bit*2
      forced := if valid then forced &&& must else must
      valid := true
      if forced == 0 then break
    guard valid
    if forced != 0 then
      let mut bit := 1
      for i in ids do
        if (forced &&& bit) != 0 then y := y.set! i 2
        bit := bit*2
  return y

def cubic (c : Cone) (x : State) : Bool := Id.run do
  for u in c do
    for v in c do
      for w in c do
        let mut e := 0
        for i in d do
          for j in d do
            for k in d do
              if x[id3 i j k]! != 1 then e := e + u[i]! * v[j]! * w[k]!
        if 9*e > 5*u.sum*v.sum*w.sum then return false
  return true

def exclude (job : Job) (x : State) : Nat → Bool
  | 0 => false
  | gas+1 => Id.run do
    let some y := narrow job x | return true
    if y != x then return exclude job y gas
    let some i := job.o.find? (fun j => y[j]! == 0) | return cubic job.c y
    return exclude job (y.set! i 1) gas && exclude job (y.set! i 2) gas

def check (c : Cone) : Bool :=
  exclude (setup c) (Array.replicate 125 0) 130

end Link

namespace Link
open Rank Cells

-- Divide the larger search trees into independently checked subtrees.
def divide (job : Job) (x : State) (levels : Nat) : Nat → List State
  | 0 => [x]
  | gas+1 => Id.run do
    if levels == 0 then return [x]
    let some y := narrow job x | return []
    if y != x then return divide job y levels gas
    let some i := job.o.find? (fun j => y[j]! == 0) | return [y]
    return divide job (y.set! i 1) (levels-1) gas ++ divide job (y.set! i 2) (levels-1) gas

def verify (rows : List Vec) : Bool := Id.run do
  let cs := generate rows
  if rows.length != 90 || cs.length != 4672 then return false
  let points := cs.filterMap fun c => if c.length == 1 then some c.head! else none
  if points.length != 113 || (cases points).length != 46 then return false
  let mut tasks := (cases points).map fun p => Task.spawn fun _ => solve p
  for c in cs do
    if c.length < 2 then continue
    if c.length == 2 && c.head!.sum ≤ 6 then
      let job := setup c
      for x in divide job (Array.replicate 125 0) 7 130 do
        tasks := (Task.spawn fun _ => exclude job x 130) :: tasks
    else
      tasks := (Task.spawn fun _ => check c) :: tasks
  return tasks.all fun t => t.get
end Link
