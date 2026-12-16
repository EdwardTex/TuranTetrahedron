from pathlib import Path
import sys
n=int(sys.argv[1])
assert 31588352 % n == 0 and 1048576 % n == 0
for j in range(n):
  k=j*(31588352//n)
  u=j*(1048576//n)
  Path(f'Run{j}.lean').write_text(f'''import Masks
namespace Cover7
set_option maxHeartbeats 0
theorem run6part{j} : sweep (fun i => check6 ({u}+i)) {1048576//n} = true := by native_decide
theorem run7part{j} : sweep (fun i => check7 ({k}+i)) {31588352//n} = true := by native_decide
end Cover7
''')
