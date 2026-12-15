from fractions import Fraction as F
from template import counts
from decimal import Decimal
def analyze(L,M,sets,score,S,q):
 c=counts()
 a=sum(k*sum(L[i][0]for i in sets[r])for r,k in c.items())
 b=sum(k*sum(L[i][1]for i in sets[r])for r,k in c.items())
 u=sum(k*score[r][0]for r,k in c.items())
 v=sum(k*score[r][1]for r,k in c.items())
 assert 9*u>=5*v>=0 and 9*a>5*b>0
 val=F(1000*M*a+471*S*u,1000*M*b+471*S*v)
 def report(t,x):
    print(t,x,Decimal(x.numerator)/x.denominator)
 print("template rows",sorted(c.items()),"seed A B",a,b,"correction U V",u,v)
 report("excess",F(a,b)-F(5,9))
 report("ratio",F(471*S*v,1000*M*b))
 report("pure lift floor",F(5,9)+F((9*a-5*b)*1000*M,9*(1000*M*b+471*S*v)))
 report("actual floor",val)
 report("distance from row optimum",q-val)
 assert val<=q
