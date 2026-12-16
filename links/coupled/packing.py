"""Minimum possible worst spread in a maximum-size triple packing."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'echo'))
from prices import read

def cost(n,H,face_only,diagonal):
    k = n//3
    D = [[k*int(diagonal) if i==j else sum(i in e and j in e for e in H)
          for j in range(n)] for i in range(n)]
    indices = [[] for _ in range(n)]
    for t in combinations(range(n),3):
        if face_only and t not in H:
            continue
        col = [sum(D[i][j] for i in t) for j in range(n) if diagonal or j not in t]
        indices[t[0]].append((sum(1<<x for x in t), max(col)-min(col) if col else 0))
    @lru_cache(None)
    def opt(A):
        if A.bit_count() < 3:
            return 0
        i = (A&-A).bit_length()-1
        best = opt(A^(1<<i)) if A.bit_count()%3 else 3*n+1
        for m,d in indices[i]:
            if m&A==m and d<best:
                best=min(best,max(d,opt(A^m)))
                if best==0:
                    break
        return best
    return opt((1<<n)-1)

def main(path):
    results = {n:Counter() for n in range(3,14)}
    for n,j,h in read(path):
        row = tuple(cost(n,h,a,b) for a,b in [(False,False),(True,False),(True,True)])
        results[n][row]+=1
    print('n : (unrestricted, faces, faces with k on diagonal) -> count')
    for n,c in results.items():
        print(n, sorted(c.items()))
    assert sum(sum(c.values()) for c in results.values())==218

if __name__ == '__main__':
    main(sys.argv[1])
