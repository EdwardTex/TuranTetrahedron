"""Run from a clean directory, using Python 3.12, NumPy, SciPy and g++."""
from pathlib import Path
from itertools import combinations as comb, permutations
import ctypes as ct
from fractions import Fraction
import sys, json, time, tempfile, subprocess, os, hashlib

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / 'search'))
import exactify_five_root as ef
import numpy as np
K = 10**12
TRIPLES = list(comb(range(7),3))

def pointed_weights(x):
    triples = list(comb(range(5),3))
    codes = np.full((1024,5),1024)
    for p in permutations(range(5)):
        bits = [triples.index(tuple(sorted(p[i] for i in e))) for e in triples]
        masks = np.arange(1024)
        relabeled = sum(((masks >> b) & 1) << j for j,b in enumerate(bits))
        codes[:,p[0]] = np.minimum(codes[:,p[0]], relabeled)
    reps = np.unique(codes)
    assert len(reps)==90 and len(x)==90 and all(type(a)==int and abs(a)<K for a in x)
    weights = np.array(x,dtype=np.int64)[np.searchsorted(reps,codes)]
    table = np.zeros((1024,32,2),np.int64)
    table[:,:,1] = weights.sum(axis=1)[:,None]
    for h in range(32):
        table[:,h,0] = sum(weights[:,i]*((h>>i)&1) for i in range(5))
    positions=[]
    for S in comb(range(7),5):
        pair = tuple(sorted(set(range(7))-set(S)))
        edges = [TRIPLES.index(tuple(sorted(pair+(i,)))) for i in S]
        assert edges==sorted(edges)
        positions.append([sum(1<<TRIPLES.index(e) for e in comb(S,3)),sum(1<<j for j in edges)])
    return np.array(positions,dtype=np.int64), table, dict(zip(map(int,reps),x))

def instrument(source):
    # Only record the original verifier's (mask, numerator) stream.
    for old, new in [
        ('vector<ThreadBest> best(nth);','vector<ThreadBest> best(nth); vector<vector<int64_t>> dump(nth);'),
        ('best[tid].count++;','if(num>INT64_MAX||num<INT64_MIN) abort(); dump[tid].push_back(m7);dump[tid].push_back(num);best[tid].count++;'),
        ('ThreadBest ans;uint64_t total=0;', 'ofstream dst("all.bin",ios::binary);for(auto &q:dump)dst.write((char*)q.data(),8*q.size()); if(!dst) abort(); ThreadBest ans;uint64_t total=0;')]:
        assert source.count(old)==1
        source=source.replace(old,new)
    return source

def check_witness(g,lookup):
    tot=hit=0
    def edge(t):
        return (g>>TRIPLES.index(tuple(sorted(t))))&1
    # Check by averaging over all 5040 labelings, 48 per pointed subset.
    for p in permutations(range(7)):
        code=min(sum(edge(t)<<j for j,t in enumerate(comb((p[0],)+q,3))) for q in permutations(p[1:5]))
        w=lookup[code]
        tot+=w
        hit+=w*edge((p[0],p[5],p[6]))
    return hit,tot

def main(tmp,comparison=False):
    start=time.monotonic()
    path=ROOT/('comparison.json' if comparison else 'candidate.json')
    print('sha256',hashlib.sha256(path.read_bytes()).hexdigest())
    cert=json.loads(path.read_text())
    import six_coverage as six
    six.check(cert["H_representatives"])
    positions,table,lookup=pointed_weights(cert['weights'])
    import filters
    pos,ftab=filters.prepare()
    beta=cert['filters']
    assert len(beta)==3 and all(type(y)==int and y>=0 for y in beta)
    assert max(map(abs,cert['weights']))+sum(beta)<K
    beta=np.array(beta,dtype=np.int64)
    print('nonnegative multipliers over 10^12', beta)
    src=instrument(ef.generate_verifier())
    ef.generate_verifier=lambda:src
    res=ef.verify(cert,tmp,int(os.environ.get('THREADS',8)),cross_check_pricing=True)
    D=res['denominator']
    assert D==322560000000000000 and res['raw_count']==13051375
    print('raw coefficient maximum (both scans)',res['numerator'], '/',D)
    data=np.memmap('all.bin',mode='r',dtype=np.int64).reshape((-1,2))
    assert len(data)==13051375 and data[:,1].max()==res['numerator']
    subprocess.run(['g++','-O3','-std=c++17','-march=native','-fPIC','-shared',
                    str(ROOT/'correction.cpp'),'-o','correction.so'],check=True)
    fn=ct.CDLL(str(tmp/'correction.so')).compute
    ptr=np.ctypeslib.ndpointer(dtype=np.int64,flags='C_CONTIGUOUS')
    fn.argtypes=[ct.c_size_t,ptr,ptr,ptr,ptr]
    fn.restype=None
    count=ct.CDLL(str(tmp/'correction.so')).select_counts
    count.argtypes=fn.argtypes
    count.restype=None
    u,v=0,1
    without_u,without_v=0,1
    equal=0
    for begin in range(0,len(data),100000):
        rows=data[begin:begin+100000]
        sums=np.empty_like(rows,subok=False)
        fn(len(rows),rows,positions,table,sums)
        counts=np.empty((len(rows),3,2),dtype=np.int64)
        count(len(rows),rows,pos,ftab,counts)
        assert counts.min()>=0 and counts.max()<=35
        corrected=sums-3*np.einsum('ijk,j->ik',counts,beta)
        # From this point all arithmetic uses arbitrary precision Python integers.
        for (g,n),(a,b),(a0,b0) in zip(rows.tolist(),corrected.tolist(),sums.tolist()):
            p0=n*(105*K)+D*a0
            q0=D*(105*K+b0)
            if p0*without_v>q0*without_u:
                without_u,without_v=p0,q0
                unfiltered_witness=g,n,a0,b0
            
            p=n*(105*K)+D*a
            q=D*(105*K+b)
            diff=p*v-q*u
            if diff>0:
                u,v=p,q
                witness=g,n,a,b
                equal=1
            elif diff==0:
                equal+=1
    g,n,a,b=witness
    for test in [g,unfiltered_witness[0]]:
        direct=filters.direct(test)
        aux=np.empty((1,3,2),dtype=np.int64)
        count(1,np.array([[test,0]],dtype=np.int64),pos,ftab,aux)
        assert np.array_equal(direct,aux[0])
    ca,cb=3*(beta@filters.direct(g))
    assert check_witness(g,lookup)==(48*(a+int(ca)),48*(b+int(cb)))
    without=Fraction(without_u,without_v)
    print('same certificate without filters',without,float(without),'witness',unfiltered_witness)
    print('counts at unfiltered maximum',filters.direct(unfiltered_witness[0]).tolist())
    _,five=ef.validate_arithmetic(cert)
    from exactify_five_root import rebuild_components,components_at,root_gram
    _,edge,squares,stat=rebuild_components(cert)
    roots=[root_gram(cert,s) for s in (0,1)]
    assert n==sum(components_at(g,cert,(edge,squares,stat),roots))+sum(ef.five_at(g,five).values())
    bound=Fraction(u,v)
    if comparison:
        assert not np.any(beta) and without==bound
    else:
        import barrier
        separation=barrier.check(data,D,json.loads((ROOT/"barrier.json").read_text()))
        assert bound<separation and max(map(abs,cert["weights"]))*2<=K
    prev=Fraction(249539915318795,447374387129472)
    print('rows',len(data),'tight rows',equal,'witness g,N,A,B',witness)
    print('bound',bound, 'decimal',float(bound),'improvement',float(prev-bound))
    print('elapsed seconds',round(time.monotonic()-start,3))
    assert Fraction(5,9)<bound<prev
    target=ROOT/('comparison.txt' if comparison else 'target.txt')
    assert bound==Fraction(target.read_text().strip())
    print('PASS')
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Enable Python assertions')
    with tempfile.TemporaryDirectory() as d:
        os.chdir(d)
        assert sys.argv[1:] in ([],["--comparison"])
        main(Path(d),bool(sys.argv[1:]))
