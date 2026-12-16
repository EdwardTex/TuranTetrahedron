import Types
import Mathlib.Data.Fintype.Basic
namespace Loom.Board
abbrev X := Fin 6
def arrow (i j : X) : Bool :=
  ((i.val+(if min i.val j.val < 3 then 1 else 2))%3 == j.val%3)
def face (i j k : X) : Bool :=
  !(i.val%3 == j.val%3 && j.val%3 == k.val%3) &&
  !(arrow i j && arrow i k) && !(arrow j k && arrow j i) && !(arrow k i && arrow k j)
def edge (i j : X) : Nat :=
   let x := min i.val j.val
   1 <<< ((x*(11-x))/2 + max i.val j.val)
def tri (i j k : X) := edge i j ||| edge i k ||| edge j k
def rows (i : Fin 2) := (List.finRange 6).filter (fun j => j.val/3 == i.val)
def allRows (i j k : Fin 2) :=
  ((rows i).map (fun a => ((rows j).map (fun b =>
     ((rows k).map (fun c => (face a b c).toNat)).sum)).sum)).sum
theorem free : ∀ a b c d : X, face a b c = true → face a b d = true →
    face a c d = true → face b c d = false := by native_decide
theorem balanced : ∀ i j k : Fin 2, allRows i j k = 15 := by native_decide
def cuts : List Nat := [33024,6144,3,2052,1572864,270336,17,1048608,163840,192,1088,327680,4480,525824,134,8832,66304,151552,266,8212,65560,548864,1058,16420,131112,720896]
theorem forward : ∀ i j k, face i j k = true → tri i j k ∈ cuts := by native_decide
theorem back : ∀ r ∈ cuts, ∃ i j k, face i j k = true ∧ tri i j k = r := by
  have h : (cuts.all fun r => decide (∃ i j k, face i j k = true ∧ tri i j k = r)) = true := by
    native_decide
  intro r hr
  exact of_decide_eq_true ((List.all_eq_true.mp h) r hr)
def valid (n : Nat) := cuts.all fun t => n &&& t != t
theorem same (n : Nat) : legal n = valid n := by
  simp only [legal,valid,cuts,List.all_cons,List.all_nil,Bool.and_true,Bool.and_assoc]
theorem legal_iff (n : Nat) : legal n = true ↔
    ∀ i j k, face i j k = true → n &&& tri i j k ≠ tri i j k := by
  rw [same,valid,List.all_eq_true]
  constructor
  · intro h i j k hf
    simpa using h _ (forward i j k hf)
  · intro h t ht
    obtain ⟨i,j,k,h1,rfl⟩ := back _ ht
    simpa using h i j k h1
def select (s : V) := (List.finRange 6).filter (fun i => s.val >>> i.val &&& 1 == 1)
def inside (s : V) := ((select s).flatMap fun i =>
  (select s).map fun j => edge i j).foldl (fun a b => a ||| b) 0
theorem corners : ∀ s : V, pairs s = inside s ∧ card s = (select s).length := by native_decide
#print axioms legal_iff
#print axioms free
#print axioms balanced
#print axioms corners
end Loom.Board
