"""Translation of squared deficits. Exact constants, adversarial examples and recorded signs.
Run with python -B translation134.py from the computations directory. The endpoint inputs
remain conditional on the independent interval transformations and paper hypotheses.
"""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from math import prod
import re
assert __debug__

def ratio(k):return Q(k-21,k+3)
def alpha(r):return (1-r)/(1+r)
def price(r,t,x,y):return t*y-t*r*r*x/(1-(1-r*r)*t)
def loss(r,a,b):
    assert 0<r<1 and min(a,b)>=0
    z=(b-r*a)**2/(1-r*r)
    return 0 if b<=r*a else b*b-a*a if a<=r*b else z
def scale(k):
    return Q(226*227,(k-1)*(k-2))

def endpoints(file):
    data=Path(file).read_text(encoding='utf8')
    table=[(Q(a)/10**6,Q(b)/10**6) for a,b in re.findall(r'^  [(](-?\d+), (-?\d+)[)]',data,re.M)]
    assert len(table)==95
    return dict(enumerate(table,229))
tab=endpoints('../lean/endpoints133/Readings133.lean')
assert tab[229][1]<Q('-4.30') and all(tab[k][0]>0 for k in range(230,324))
C=Q('1.000001')
def gap(i,k,w):
    v=scale(k)*tab[k+1][0]-w*scale(i)*tab[i+1][1]
    return min(v/C,v)-1+w
m,k=min((gap(k-2,k,ratio(k)),k) for k in range(252,322))
assert k==321 and Q('.48272379')<m<Q('.482724')
assert min(scale(k)*tab[k+1][0] for k in range(270,323))>8*C
assert gap(320,322,Q(1,2))>1
p=prod(ratio(j) for j in [318,320,322])
assert p==Q(685377,864025)
w=1+ratio(322)*(1+ratio(320))
g=gap(316,322,p)
assert Q('.19725346')<g<Q('.19725347')
eps=Q('1.23e-6')
assert g-3*eps<Q('.19725')<Q('.197250036')<g-w*eps
assert m-eps>Q('.48272')
print('PASS old six-place table. Reserve >8, direct >.48272 and grouped >.197250036 after weighting')
def arc(t):
    x,y=map(Q,t[1:-1].split(' +/- '))
    return x-y,x+y
full={}
for s in Path('read133.log').read_text().splitlines():
    if re.match(r'^\d+ center,',s):
        seq=re.findall(r'\[[^]]+\]',s)
        assert len(seq)==6
        full[int(s.split()[0])]=arc(seq[-2])[0],arc(seq[-1])[1]
assert set(full)==set(range(229,325))
assert all(tab[k][0]<=full[k][0]<=full[k][1]<=tab[k][1] for k in tab)
tab=full
assert min(gap(k-2,k,ratio(k)) for k in range(252,322))>Q('.482725')
assert full[324][0]<0<full[324][1]
C=Q(1)  # even reserve is exactly one
assert gap(316,322,p)>Q('.1972549') and gap(316,322,p)-3*eps>Q('.19725')
print('PASS unrounded log endpoints and exact even reserve support both finer printed margins')
bound=sum(Q(12,k-9) for k in range(272,544,2))
assert Q('4.27229695027')<bound<Q('4.27229695028')
for K in (272,544,1088):
    for a in (0,1):
        q=sum(alpha(ratio(k)) for k in range(K+a,2*K,2))
        assert q<=bound and (q==bound)==(K==272 and a==0)
        for k in range(K+a,2*K,2):
            assert alpha(ratio(k))==Q(12,k-9)
            assert 2*alpha(ratio(2*k-a+2))<2*alpha(ratio(2*k-a))<alpha(ratio(k))
print('PASS sharp dyadic constant between 4.27229695027 and 4.27229695028')
# Support slopes for signed arguments. At interior maxima use integer squares
# for the positive perturbations, so the maximizing slope is rational.
def maximizing(r,x,y):
    if x<=0:return Q(y>x)
    if y<=x*r*r:return Q(0)
    if x<=y*r*r:return Q(1)
    from math import isqrt
    s,v=isqrt(x),isqrt(y)
    assert s*s==x and v*v==y
    return (1-r*s/v)/(1-r*r)
def support_test(r,t,x,y):
    if t==0:return y<=r*r*x
    if t==1:return x<=r*r*y
    return x>0 and (1-(1-r*r)*t)**2*y==r*r*x
def witness(seq,R):
    # Each endpoint slope has strict slack on the base pair.
    path=[Q(1)]
    slopes=[]
    w=Q(0)
    for r,x,y in zip(R,seq[:-1],seq[1:],strict=True):
        t=maximizing(r,x,y)
        assert 0<=t<=1
        v=price(r,t,x,y)
        assert 0<=v<=max(0,y-x)+alpha(r)*max(0,min(x,y))
        w+=v
        slopes.append(t)
        q=r*r/2 if t==0 else 2/(r*r) if t==1 else Q(y,x)
        path.append(q*path[-1])
    scale=1
    for _ in range(120):
        old=[a*scale for a in path]
        new=[a+b for a,b in zip(old,seq,strict=True)]
        if min(new)>0 and all(support_test(r,t,a,b) for r,t,a,b in zip(R,slopes,new[:-1],new[1:],strict=True)):
            break
        scale*=2
    else:raise AssertionError('no witness')
    def f(v):
        assert all(support_test(r,t,a,b) for r,t,a,b in zip(R,slopes,v[:-1],v[1:],strict=True))
        return sum(price(r,t,a,b) for r,t,a,b in zip(R,slopes,v[:-1],v[1:],strict=True))
    assert f(new)-f(old)==w
for q in product([-9,-1,0,1,4,9],repeat=4):
    witness(q,[Q(1,2),Q(9,10),ratio(322)])
for r,a,b in product([Q(1,2),Q(9,10),ratio(322)],range(11),range(11)):
    assert loss(r,a,b)-loss(r,b,a)==b*b-a*a
    assert loss(r,a,b)==price(r,maximizing(r,a*a,b*b),a*a,b*b)
print('PASS 1296 signed profiles including both corners, interior slopes, overlaps and flat minima')

