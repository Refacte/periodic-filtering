"""Order-ten chart residual diagnostic, transposed to series in space.
Usage: python -B chart144116.py [cache.json], from the edition root.
An interval containing zero establishes compatibility, not formal divisibility.
"""
import sys,json
from pathlib import Path
from math import factorial
from flint import arb as R, arb_series as S, ctx
if not __debug__:raise SystemExit('enable assertions')
if len(sys.argv)==2:
    raw=Path(sys.argv[1]).read_text()
else:
    from multi115 import generate
    raw=generate()
d,f=json.loads(raw)
ctx.prec=900
ctx.cap=200
N=11
assert all(len(s)==N+1 for s in [*d,*f[0],*f[1]])
assert len(f)==2 and len(f[0])==len(f[1])==200
def co(x):
    if isinstance(x,A):return x
    if isinstance(x,S):return A([x])
    return A([S([x])])
class A:
    def __init__(self,s):
        self.x=s
    def __add__(self,y):
        z=co(y).x
        u,v=sorted([self.x,z],key=len)
        return A([a+b for a,b in zip(u,v)]+v[len(u):])
    __radd__=__add__
    def __neg__(self):return A([-q for q in self.x])
    def __sub__(self,y):return self+(-co(y))
    def __rsub__(self,y):return (-self)+y
    def __mul__(self,y):
        p,q=self.x,co(y).x
        z=[S([]) for _ in range(min(N,len(p)+len(q)-1))]
        for i,a in enumerate(p):
            for j,b in enumerate(q[:N-i]):z[i+j]+=a*b
        return A(z)
    __rmul__=__mul__
    def inv(self):
        p=self.x
        q=[1/p[0]]
        for i in range(1,N):
            q.append(-q[0]*sum((p[j]*q[i-j] for j in range(1,min(len(p),i+1))),S([])))
        return A(q)
    def __truediv__(self,y):return self*co(y).inv()
    def exp(self):
        x=self.x
        q=[x[0].exp()]
        for i in range(1,N):
            q.append(sum((j*x[j]*q[i-j] for j in range(1,min(len(x),i+1))),S([]))/i)
        return A(q)
    def log(self):
        x=self.x+[S([])]*(N-len(self.x))
        q=[x[0].log()]
        for i in range(1,N):
            q.append((i*x[i]-sum((j*q[j]*x[i-j] for j in range(1,i)),S([])))/(x[0]*i))
        return A(q)
    def test(self,name):
        xs=self.x
        assert len(xs)==11 and all(x.prec>=200 for x in xs)
        err=max(abs(t).upper() for x in xs for t in x.coeffs())
        print(name,'max scaled magnitude',err.str(9),flush=True)
        for k in range(11):
            for j in range(200):
                t=xs[k][j]
                assert t.contains(0),(name,k,j,t.str(9))
        assert err<R('1e-175')
def load(v):return A([S([R(s)]) for s in v[:11]])
scale=R('.15')
def cast(row):return A([S([R(s[j])*scale**l for l,s in enumerate(row)]) for j in range(11)])
a,he,si,b,ell,y=map(load,d)
s=co(S([0,scale]))
eps=A([S([]),S([R(2)**-24])])
h=he*eps
w=co(1)
def compute(w):
    m=(si*h+1).inv()
    q=(1+si*w.log())*m
    v=q*h
    term=co(1)
    rel=term
    for k in range(1,N):
        term=term*v
        rel+=term*(R(1)/factorial(k+1))
    return w-1-(h+s*s)*q*rel,1-(h+s*s)*m*si*v.exp()/w
for _ in range(8):
    value,jac=compute(w)
    w=w-value/jac
compute(w)[0].test('shift')
X=-s*(-w.log()*R('.5')).exp()
def evalrow(row):
    y=load(row[-1])
    for c in reversed(row[:-1]):y=y*X+load(c)
    return y
c=1-co(2)/(1+(2*a).exp())
r=(-4*a).exp()
A0,T0=map(cast,f)
A1,T1=map(evalrow,f)
def row2(B,T,d):
    W=B+1
    t=a*W
    h=t.exp()
    k=(-t).exp()
    return (a*T).exp()*(h+k+(c+d-T)*(h-k)/W)*R('.5')
((2+c)*A0-(1+A0)*T0+(2-c)*A1+(1+A1)*T1).test('row 1')
(row2(A0,T0,-2)-r*row2(A1,T1,2)).test('row 2')
print('PASS 6600 scaled interval compatibility checks')
