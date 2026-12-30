"""Independent complete-update tests for the 102 supplied filtering rules.

Usage: python -B stream.py PATH_TO_BENCHMARK
Requires python-flint 0.9.0. The input must be a trusted article benchmark
directory. Only local scripts and stored design proposals are read.
"""
from pathlib import Path
from fractions import Fraction as F
import sys, json
if not __debug__ or len(sys.argv)!=2:
    raise RuntimeError("Use assertions and provide the trusted benchmark directory.")
root=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(root))
import verify as V
import realize as R
from flint import arb,ctx
ctx.prec=224
V.STOP=1280
def slopes(a,rates,record,key,N):
    # Compute beta from integrating p and t*p on each gap. No fitted tail.
    Q,_=V.knots(a,rates,record,key)
    assert len(Q)>N
    x=arb(0)
    previous=arb(0)
    L=[V.A(r) for r in rates]
    for j in range(N):
        x1=V.A(V.measure(a,j+1))
        h=x1-x
        W=U=arb(0)
        for l in L:
            at_x,at_end=(-x*l).exp()/len(L),(-x1*l).exp()/len(L)
            W+=at_x-at_end
            U+=(at_x-at_end)/l-h*at_end
        s=(Q[j+1]-Q[j]+U)/h-W
        yield previous-s
        previous=s+W
        x=x1
def error(v):
    assert v.contains(0) and v.abs_upper()<arb('1e-24'),v
count=trials=0
for name in V.CASES:
    a,rates,_=V.settings(name)
    m=len(a)
    data=json.loads((root/'standard'/(name+'.json')).read_text('ascii'))
    for key in V.labels(a):
        prefix,tails,s=R.build(a,rates,data,key)
        n=len(prefix)
        T=(n+m-1)//m+3*s+2
        N=(T+1)*m
        taps=list(slopes(a,rates,data,key,N))
        assert len(taps)==N
        # Data vector j=0..m-1 uses lag phases a_j at the current period.
        # Zero prehistory realizes the exact full-history rule for this input.
        obs=[((i*i+17*i+3)%211)-105 for i in range(N)]
        queue=[[arb(0),arb(0)] for _ in range(s)]
        landmarks={0,s,max(0,T-3*s-2),T-2*s,T-s,T-1,T}
        for t in range(T+1):
            def history(j):
                k,p=divmod(j,m)
                return obs[(t-k)*m+p] if k<=t else 0
            y,queue[t%s]=R.update(s,history,prefix,tails,queue[t%s])
            if t in landmarks:
                ref=sum(taps[j]*history(j) for j in range((t+1)*m))
                error(y-ref)
                trials+=1
        count+=1
assert count==102
print('PASS',count,'designs,',trials,'stress points in full chronological executions against slope-drop convolution')
