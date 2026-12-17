import Std
namespace Balance

/-- Multiplicities of the directions in the square, including its centre. -/
structure Bag where
  z : Nat
  e : Nat
  w : Nat
  n : Nat
  s : Nat
  ne : Nat
  nw : Nat
  se : Nat
  sw : Nat
  deriving DecidableEq, Repr

namespace Bag
def size (x : Bag) := x.z+x.e+x.w+x.n+x.s+x.ne+x.nw+x.se+x.sw
def bal (x : Bag) : Prop :=
   x.e+x.ne+x.se = x.w+x.nw+x.sw ∧ x.n+x.ne+x.nw = x.s+x.se+x.sw
def sub (x y : Bag) : Prop :=
   x.z ≤ y.z ∧ x.e ≤ y.e ∧ x.w ≤ y.w ∧ x.n ≤ y.n ∧ x.s ≤ y.s ∧
   x.ne ≤ y.ne ∧ x.nw ≤ y.nw ∧ x.se ≤ y.se ∧ x.sw ≤ y.sw
def cut (x y : Bag) : Bag :=
  ⟨x.z-y.z,x.e-y.e,x.w-y.w,x.n-y.n,x.s-y.s,x.ne-y.ne,x.nw-y.nw,
   x.se-y.se,x.sw-y.sw⟩
def add (x y : Bag) : Bag :=
  ⟨x.z+y.z,x.e+y.e,x.w+y.w,x.n+y.n,x.s+y.s,x.ne+y.ne,x.nw+y.nw,
   x.se+y.se,x.sw+y.sw⟩
def empty : Bag := ⟨0,0,0,0,0,0,0,0,0⟩
def small (x : Bag) : Prop := 0 < x.size ∧ x.size ≤ 4 ∧ x.bal

set_option maxHeartbeats 1000000 in
theorem step (x : Bag) (h : x.bal) (h0 : 0 < x.size) :
   ∃ y : Bag, y.small ∧ y.sub x := by
  unfold bal at h
  unfold size at h0
  by_cases h1 : 1 ≤ x.z
  · exact ⟨⟨1,0,0,0,0,0,0,0,0⟩, by unfold small bal size; simp, by simpa [sub] using h1⟩
  by_cases h2 : 1 ≤ x.e ∧ 1 ≤ x.w
  · exact ⟨⟨0,1,1,0,0,0,0,0,0⟩, by unfold small bal size; simp, by simpa [sub] using h2⟩
  by_cases h3 : 1 ≤ x.n ∧ 1 ≤ x.s
  · exact ⟨⟨0,0,0,1,1,0,0,0,0⟩, by unfold small bal size; simp, by simpa [sub] using h3⟩
  by_cases h4 : 1 ≤ x.ne ∧ 1 ≤ x.sw
  · exact ⟨⟨0,0,0,0,0,1,0,0,1⟩, by unfold small bal size; simp, by simpa [sub] using h4⟩
  by_cases h5 : 1 ≤ x.nw ∧ 1 ≤ x.se
  · exact ⟨⟨0,0,0,0,0,0,1,1,0⟩, by unfold small bal size; simp, by simpa [sub] using h5⟩
  by_cases h6 : 1 ≤ x.e ∧ 1 ≤ x.n ∧ 1 ≤ x.sw
  · exact ⟨⟨0,1,0,1,0,0,0,0,1⟩, by unfold small bal size; simp, by simpa [sub] using h6⟩
  by_cases h7 : 1 ≤ x.e ∧ 1 ≤ x.s ∧ 1 ≤ x.nw
  · exact ⟨⟨0,1,0,0,1,0,1,0,0⟩, by unfold small bal size; simp, by simpa [sub] using h7⟩
  by_cases h8 : 1 ≤ x.w ∧ 1 ≤ x.n ∧ 1 ≤ x.se
  · exact ⟨⟨0,0,1,1,0,0,0,1,0⟩, by unfold small bal size; simp, by simpa [sub] using h8⟩
  by_cases h9 : 1 ≤ x.w ∧ 1 ≤ x.s ∧ 1 ≤ x.ne
  · exact ⟨⟨0,0,1,0,1,1,0,0,0⟩, by unfold small bal size; simp, by simpa [sub] using h9⟩
  by_cases h10 : 2 ≤ x.e ∧ 1 ≤ x.nw ∧ 1 ≤ x.sw
  · exact ⟨⟨0,2,0,0,0,0,1,0,1⟩, by unfold small bal size; simp, by simpa [sub] using h10⟩
  by_cases h11 : 2 ≤ x.w ∧ 1 ≤ x.ne ∧ 1 ≤ x.se
  · exact ⟨⟨0,0,2,0,0,1,0,1,0⟩, by unfold small bal size; simp, by simpa [sub] using h11⟩
  by_cases h12 : 2 ≤ x.n ∧ 1 ≤ x.se ∧ 1 ≤ x.sw
  · exact ⟨⟨0,0,0,2,0,0,0,1,1⟩, by unfold small bal size; simp, by simpa [sub] using h12⟩
  by_cases h13 : 2 ≤ x.s ∧ 1 ≤ x.ne ∧ 1 ≤ x.nw
  · exact ⟨⟨0,0,0,0,2,1,1,0,0⟩, by unfold small bal size; simp, by simpa [sub] using h13⟩
  have hx : x.e = 0 ∨ x.w = 0 := by clear h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13; omega
  have hy : x.n = 0 ∨ x.s = 0 := by clear h1 h2 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13; omega
  have ha : x.ne = 0 ∨ x.sw = 0 := by clear h1 h2 h3 h5 h6 h7 h8 h9 h10 h11 h12 h13; omega
  have hb : x.nw = 0 ∨ x.se = 0 := by clear h1 h2 h3 h4 h6 h7 h8 h9 h10 h11 h12 h13; omega
  clear h2 h3 h4 h5
  rcases hx with he|he <;> rcases hy with hn|hn <;>
   rcases ha with hd|hd <;> rcases hb with hq|hq <;>
   simp [he,hn,hd,hq] at * <;> omega


theorem restore (x y : Bag) (h : y.sub x) : y.add (x.cut y) = x := by
  cases x; cases y
  simp only [sub, add, cut, Bag.mk.injEq] at *
  omega

def combine : List Bag → Bag
  | [] => empty
  | y :: t => y.add (combine t)

theorem decompose (x : Bag) (h : x.bal) :
    ∃ l : List Bag, combine l = x ∧ ∀ b ∈ l, b.small := by
  by_cases h0 : 0 < x.size
  · obtain ⟨y,hy,hs⟩ := step x h h0
    have hb : (x.cut y).bal := by
      have he := hy.2.2
      simp only [bal, sub, cut] at *
      omega
    have lt : (x.cut y).size < x.size := by
      have he := hy.1
      simp only [size, sub, cut] at *
      omega
    obtain ⟨l,eq,all⟩ := decompose (x.cut y) hb
    refine ⟨y::l, by rw [combine,eq,restore x y hs],?_⟩
    intro b hmem
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact hy
    · exact all b hm
  · refine ⟨[],?_,by simp⟩
    cases x
    simp only [size,combine,empty,Bag.mk.injEq] at *
    omega
termination_by x.size

#print axioms decompose
end Bag
end Balance
