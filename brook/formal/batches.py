from pathlib import Path
from sys import argv
N=6478
K=112
for j in range(K):
  start=j*N//K
  n=(j+1)*N//K-start
  Path(f'Sweep{j}.lean').write_text(f'''import PriceCheck
set_option maxHeartbeats 0
namespace Tide
theorem verified{j} :
    OrbitFast.sweep (fun b => block ({start}+b)) {n} = true := by native_decide
end Tide
''')
s='import PriceCheck\n'+''.join(f'import Sweep{j}\n' for j in range(K))+'''
namespace Tide
open OrbitFast
theorem hits {n : Nat} {f : Nat → Bool} (h : sweep f n = true) :
    ∀ i, i < n → f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [sweep, Bool.and_eq_true] at h
    intro i hi
    by_cases e : i = n
    · exact e.symm ▸ h.1
    · exact ih h.2 i (by omega)

private theorem tail {f : Nat → Bool} {a b : Nat}
    (left : ∀ i, i < a → f i = true) (right : sweep (fun i => f (a+i)) b = true) :
    ∀ i, i < a+b → f i = true := by
  intro i h
  by_cases p : i < a
  · exact left i p
  · have q := hits right (i-a) (by omega)
    simpa only [Nat.add_sub_of_le (Nat.le_of_not_gt p)] using q

set_option maxHeartbeats 1000000
theorem allBlocks : ∀ i, i < 6478 → block i = true := by
  have s0 : ∀ i, i < 0 → block i = true := by intro i hi; omega
'''
for j in range(K):
  start=j*N//K
  n=(j+1)*N//K-start
  s+=f'  have s{j+1} := tail (a:={start}) (b:={n}) (f:=block) s{j} verified{j}\n'
s+=f'  exact s{K}\n#print axioms allBlocks\nend Tide\n'
Path('Complete.lean').write_text(s)
