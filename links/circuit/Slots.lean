namespace Slots
set_option maxHeartbeats 20000000
def load (a b c d e : Nat) : Nat :=
  (if a == 1 then 2 else 0) +
  (if a == 0 && b == 1 then 3 else 0) +
  (if a+b == 0 && c == 1 then 3 else 0) +
  (if a+b+c == 0 && d == 1 then 3 else 0) +
  (if a == 2 && b+c+d == 0 && e == 1 then 3 else 0)
def around (a b c d e f : Nat) : Nat :=
  load a b c d e + load b c d e f + load c d e f a +
  load d e f a b + load e f a b c + load f a b c d
def rev (i : Nat) := (3-i)%3
def later (a b c d e f : Nat) : Nat :=
  around a b c d e f - 2 * ([a,b,c,d,e,f].count 1)
def ok (a b c d e f : Nat) : Bool :=
  decide (around a b c d e f + around (rev f) (rev e) (rev d) (rev c) (rev b) (rev a) ≤ 30 ∧
  later a b c d e f + later (rev f) (rev e) (rev d) (rev c) (rev b) (rev a) ≤ 24)
def letters := [0,1,2]
def checked (a b : Nat) : Bool :=
  letters.all fun c => letters.all fun d => letters.all fun e => letters.all fun f => ok a b c d e f
theorem words : (letters.all fun a => letters.all fun b => checked a b) = true := by decide +kernel
#print axioms words
end Slots
