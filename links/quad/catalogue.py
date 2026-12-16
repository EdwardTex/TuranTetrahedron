"""Rank on the zero-sum space after adding floor(n/3) to the diagonal."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"echo"))
from prices import read
from fractions import Fraction as Q
from collections import Counter
from sys import argv
def rank(A):
    A=[[Q(x) for x in r] for r in A]
    h=0
    for j in range(len(A)):
        ix=next((i for i in range(h,len(A)) if A[i][j]),None)
        if ix is None:continue
        A[h],A[ix]=A[ix],A[h]
        for i in range(h+1,len(A)):
            if A[i][j]:
                t=A[i][j]/A[h][j]
                A[i]=[a-t*b for a,b in zip(A[i],A[h])]
        h+=1
    return h
D={n:Counter() for n in range(3,14)}
for n,j,H in read(argv[1]):
    k=n//3
    M=[[sum(i in t and j in t for t in H) if i!=j else k for i in range(n)] for j in range(n)]
    A=[[M[i][j]-M[i][-1]-M[-1][j]+k for i in range(n-1)] for j in range(n-1)]
    D[n][rank(A)]+=1
assert sum(sum(c.values()) for c in D.values())==218
print("n and corrected ranks with multiplicity")
for n in D:print(n,sorted(D[n].items()))
