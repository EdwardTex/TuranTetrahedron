"""Exact joint-root checks on cyclic layered templates."""
from itertools import product
from random import Random
from fractions import Fraction as F
import numpy as np
if not __debug__:raise RuntimeError()
rng=Random(1612)
def check(signs,ws):
    n=len(signs)
    x=np.repeat(np.array(ws,dtype='i8'),3)
    total=int(x.sum())
    A=np.arange(3*n)
    def arc(i,j):
        return ((j-i)%3==1+signs[min(i,j)//3])
    def H(i,j,k):
        return not(i%3==j%3==k%3) and not (arc(i,j) and arc(i,k) or arc(j,i)and arc(j,k) or arc(k,i) and arc(k,j))
    h=np.array([[[int(H(i,j,k))for k in A]for j in A]for i in A],dtype='i8')
    assert np.all((h@x)@x==total**2*5//9)
    tri=np.array([h[i] for i in A])
    K=5-9*tri
    C=K@x
    def test(f):
        v=x*f
        score=int(v@C@v)
        root=(v@K)@v
        moment=sum(int(x[i])*int(root[i])**2 for i in A)
        # score = 9*total^3*E, moment = 81*total^5*V
        assert 13*moment<=36*score*9*total**2
        assert score!=0 or not any(root)
        return bool(score)
    if n<=2:
        vectors=product((-1,0,1),repeat=len(A))
    else:
        vectors=([rng.randint(-1,1) for i in A] for _ in range(400))
    m=z=0
    for f in vectors:
        m+=1
        z+=int(not test(np.array(f)))
    assert np.max(abs(K))<=5
    return m,z
m=z=0
for n in range(1,6):
 for s in product((0,1),repeat=n):
    a,b=check(s,[1+(i%3)for i in range(n)])
    m+=a;z+=b
print('62 templates, directions',m,'zero energy',z)
