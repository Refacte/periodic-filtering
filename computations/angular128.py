"""Exact Hankel adversaries plus a conditional prefix comparison. No unknown tail input."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from flint import arb as F,ctx
import io,contextlib
if not __debug__: raise RuntimeError
def psd(H):
    # Schur elimination, respecting zero pivots exactly.
    while H:
        v=H[0]
        if v[0]<0:return False
        if not v[0] and any(v):return False
        H=[[t-(r[0]*s/v[0] if v[0] else 0) for t,s in zip(r[1:],v[1:])] for r in H[1:]]
    return True
def vectors(x,d):
    # x lists v, with trailing entries v=1 understood.
    return [sum(((t-1)**2*t**i for t in x),Q(0)) for i in range(2*d+2)]
def matrix(mu,d,r):
    return [[mu[i+j+r] for j in range(d)] for i in range(d)]
def remove(mu,d,z):
    return [[mu[i+j]-(1-z)**2*z**(i+j) for j in range(d+1)] for i in range(d+1)]
def checks(mu,d):
    return psd(matrix(mu,d,1)),not psd(remove(mu,d,Q(0)))
points=list(map(Q,('-1','-1/4','0','1/4','1','3/2','3')))
total=strong=unguarded=0
for n in range(6):
 for x in combinations_with_replacement(points,n):
    mu=vectors(x,5)
    low=min((*x,Q(1)))
    for d in range(1,6):
        b,e=checks(mu,d)
        assert not (b and e and low<=0) and not (not b and low>=0)
        assert psd(remove(mu,d,low))
        if low>0 and b and e and mu[0]>=1:strong+=1
        if low<=0 and e:unguarded+=1
        total+=1
    assert b==(low>=0) and (b and e)==(low>0)
assert unguarded>0 and strong>0
print('PASS exact PSD tests',total,'successful beyond unit energy',strong,'false positives without first form',unguarded)
assert checks(vectors([Q(-1)],1),1)==(False,True)
assert checks(vectors([Q(0)],1),1)==(True,False)
# The first test can still hold with a hidden negative atom.
assert checks(vectors([Q(-1,4),Q(3)],1),1)==(True,False)
print('PASS negative, hidden negative and zero counterexamples')
with contextlib.redirect_stdout(io.StringIO()):
    from transfer128 import X
    from adverse126 import C,geo
ctx.dps=85
a=[]
for m in range(249,259):
    V=226*227*X[m+2]/(m*(m-1))
    R=C(m)+geo(m)
    v=V/R
    a.append(v-1)
    assert 1<v<F('1.031')
P=sum(t*t for t in a)
print('conditional relative head',P.str(9))
for t in ['1','1.026','1.027']:
    out=sum((x*(1-(1+x)/F(t)))**2 for x in a)
    print('factor root',t,'relative head energy',out.str(9))
    if t=='1':assert out<F('4.05e-6')
    if t=='1.026':assert out<F('3.8e-8')
assert P<F('.00625')
for r,s in [('1.023','1.028'),('1.022','1.028'),('1.020','1.027')]:
    out=sum((x*(1-(1+x)/F(r))*(1-(1+x)/F(s)))**2 for x in a)
    print('factor roots',r,s,'relative head energy',out.str(9))
    if r=='1.023':assert out<F('6e-13')
assert F('.9999999999996')**2+F('6e-13')<1
print('PASS conditional head only, two-factor test')
