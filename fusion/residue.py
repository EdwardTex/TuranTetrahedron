import global_check as gc
from fractions import Fraction as F
def prep():
 z=[]
 for line,(i,a,b,A,B)in zip(open('joint.tsv'),gc.rows(),strict=True):
    ii,m,_,_=map(int,line.split())
    assert i==ii
    a+=sum(gc.W[k]*A[k]for k in B)
    b+=sum(gc.W[k]*B[k]for k in B)
    for g,y,w in gc.Z:
        h=gc.bits(m,g)
        a+=gc.prod(gc.perm(h)[0],gc.can(h,gc.bits(m,y)),gc.can(h,gc.bits(m,w)))
    z.append((a,b))
 return z
