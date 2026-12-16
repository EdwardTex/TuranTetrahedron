from pathlib import Path
n=32
s='import Aux\n'+''.join(f'import Run{j}\n' for j in range(n))+'''
namespace Cover7
private theorem tail {f : Nat → Bool} {a b : Nat}
    (left : ∀ i, i < a → f i = true) (right : sweep (fun i => f (a+i)) b = true) :
    ∀ i, i < a+b → f i = true := by
  intro i h
  by_cases p : i < a
  · exact left i p
  · have q := hits right (i-a) (by omega)
    simpa only [Nat.add_sub_of_le (Nat.le_of_not_gt p)] using q
'''
for t,N in [(6,1048576),(7,31588352)]:
  s+=f'''
theorem checked{t} : ∀ i, i < {N} → check{t} i = true := by
  have s0 : ∀ i, i < 0 → check{t} i = true := by intro i hi; omega
'''
  for j in range(n):
    s+=f'  have s{j+1} := tail (a:={j*N//n}) (b:={N//n}) (f:=check{t}) s{j} run{t}part{j}\n'
  s+=f'  exact s{n}\n'
s+='end Cover7\n'
Path('Checked.lean').write_text(s)
