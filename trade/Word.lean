import Std
/-! Local truth tables for an arbitrary number of ordered rows.
Arguments are in weakly increasing row order. Signs 1 and 2 are ±1 mod 3. -/
namespace TradeWord
set_option maxHeartbeats 20000000
def colors := [0,1,2]
def signs := [1,2]
def arc (s a b : Nat) := (a+s)%3 == b
def face (s t a b c : Nat) :=
  !(a == b && b == c) && !(arc s a b && arc s a c) &&
  !(arc s b a && arc t b c) && !(arc s c a && arc t c b)
def triples (P : Nat → Nat → Nat → Bool) :=
  colors.all fun a => colors.all fun b => colors.all fun c => P a b c
def count (P : Nat → Nat → Nat → Bool) :=
  (colors.flatMap fun a => colors.flatMap fun b => colors.filter (P a b)).length

theorem free : (signs.all fun s => signs.all fun t => signs.all fun u =>
    triples fun a b c => colors.all fun d =>
      !(face s t a b c && face s t a b d && face s u a c d && face t u b c d))
    = true := by decide +kernel

theorem size : (signs.all fun s => signs.all fun t =>
    face s s 0 1 2 &&
    ((count fun a b c => a < b && face s s a b c) +
      (count fun a b c => b < c && face s t a b c) == 12) &&
    (count (face s t) == 15)) = true := by decide +kernel

def shift (s a : Nat) := (a+s)%3
theorem prefixFlip : (signs.all fun s => signs.all fun t =>
    triples fun a b c =>
      (face s t a b c == face (3-s) t (shift s a) b c) &&
      (a == b || face s s a b c == face (3-s) (3-s) (shift s a) (shift s b) c) &&
      (a == b || b == c || a == c ||
        face s s a b c == face (3-s) (3-s) (shift s a) (shift s b) (shift s c)) &&
      (face s s a a c == (c == shift s a)) &&
      (face (3-s) (3-s) (shift s a) (shift s a) c == (c == a)) &&
      (face (3-s) (3-s) (shift s a) (shift s a) (shift s c) == (c == shift (3-s) a)))
    = true := by decide +kernel
#print axioms free
#print axioms size
#print axioms prefixFlip
end TradeWord

namespace TradeWord
def num (p : Nat → Bool) := (colors.filter p).length
/-- Extension counts of a two-row pair from an earlier, intermediate,
or later row, and from the two rows of the pair together. -/
theorem contributions : (signs.all fun s => signs.all fun t =>
    colors.all fun b =>
      let base := if b == 0 then 1 else 2
      let alt := if s == t then base else if b == s then 1 else 2
      (num (fun c => face t s c 0 b) == base) &&
      (num (fun c => face s t 0 c b) == alt) &&
      (num (fun c => face s t 0 b c) == alt) &&
      (num (fun c => c != 0 && face s s 0 c b) +
        num (fun c => c != b && face s t 0 b c) == base + alt - (if b == 0 then 0 else 1)) &&
      (b == 0 || ((num (fun c => face t s c 0 b) == 2) &&
        (num (fun c => face s s 0 b c) == 2))))
    = true := by decide +kernel
#print axioms contributions
end TradeWord
