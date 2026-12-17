import Std
namespace Curve

-- Test a weighted maximal row inequality after clearing rational factors.
def sum (s : List (Int × Int)) : Int :=
  match s with
  | [] => 0
  | (m,x)::u => m*x + sum u

theorem positive (s : List (Int × Int))
    (h : ∀ p ∈ s, 0 < p.1 ∧ 0 ≤ p.2) :
    0 ≤ sum s ∧ (sum s = 0 → ∀ p ∈ s, p.2 = 0) := by
  induction s with
  | nil => simp [sum]
  | cons p s ih =>
    obtain ⟨m,x⟩ := p
    obtain ⟨hm,hx⟩ := h (m,x) (by simp)
    have hm' : 0 < m := hm
    have hx' : 0 ≤ x := hx
    obtain ⟨hs, hz⟩ := ih (fun u hu => h u (by simp [hu]))
    have hh := Int.mul_nonneg (Int.le_of_lt hm') hx'
    simp only [sum]
    refine ⟨by omega, ?_⟩
    intro he u hu
    have heq : x = 0 := by
      apply Classical.byContradiction
      intro hn
      have := Int.mul_pos hm' (show 0 < x by omega)
      omega
    rw [heq, Int.mul_zero] at he
    rcases List.mem_cons.mp hu with rfl | q
    · exact heq
    · exact hz (by omega) u q

theorem no_strict_row (s : List (Int × Int))
    (h : ∀ p ∈ s, 0 < p.1 ∧ 0 ≤ p.2) (bad : ∃ p ∈ s, 0 < p.2)
    (inequality : sum s ≤ 0) : False := by
  obtain ⟨hn, hz⟩ := positive s h
  obtain ⟨p,hp,hg⟩ := bad
  have := hz (by omega) p hp
  omega

theorem rank_squeeze (base kernel lifted nullity dimension actual : Nat)
    (size : dimension = base + kernel)
    (count : lifted + nullity = kernel)
    (lower : base + lifted ≤ actual)
    (upper : actual + nullity ≤ dimension) :
    actual = base + lifted := by omega

def read (h : IO.FS.Handle) (n : Nat) : IO (Array Int) := do
  let some z := ((← h.getLine).trim.splitOn " ").mapM String.toInt?
    | throw (IO.userError "integer")
  unless z.length == n do throw (IO.userError "dimension")
  return z.toArray

def dot (a b : Array Int) (off : Nat := 0) : Int := Id.run do
  let mut x := 0
  for i in [:b.size] do x := x+a[off+i]!*b[i]!
  return x

def verify : IO Unit := do
  let f ← IO.FS.Handle.mk "checks.txt" .read
  let g ← IO.FS.Handle.mk "witness.txt" .read
  let w ← read f 649
  let e ← read f 649
  let #[d] ← read g 1 | throw (IO.userError "missing denominator")
  let mut z := #[]
  for _ in [:649] do
    let #[x] ← read g 1 | throw (IO.userError "value")
    z := z.push x
  unless d > 0 && w.all (fun x => x>0) && w.foldl (·+·) 0 == 139968 &&
      dot e w == 0 && dot e z == 56*139968*d do throw (IO.userError "density shift")
  for _ in [:165] do
    let ab ← read f 1298
    unless dot ab w == 0 && dot ab z == d * dot ab w 649 do throw (IO.userError "stationary")
  for _ in [:101] do
    let c ← read f 649
    unless dot c w == 0 && dot c z == 0 do throw (IO.userError "kernel")
  unless (← f.getLine).trim == "" && (← g.getLine).trim == "" do throw (IO.userError "extra")
  IO.println "Verified 649 weights, density derivative, 165 stationarity, 98 extra and 3 product derivatives."
#print axioms no_strict_row
#print axioms rank_squeeze
end Curve
def main : IO Unit := Curve.verify
