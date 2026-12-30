"""Optional ball evaluations of the finite-block constants.
Requires python-flint 0.9.0. The proofs do not depend on these values.
"""
from flint import arb as A,ctx
from math import prod
if not __debug__:raise RuntimeError
ctx.prec=240
z=A(1).exp()
q=1/z
r=(-A(1)/4).exp()
T=(r*z*z-z)/(1-r)
assert T>4
g=A(7)/240
x=q*q
def periodic(d):
    X=(-A(d)-A(3)/2).exp()
    C=g/(1+2*r*X)
    def b(k):
        return sum(c*T**(k-p) for p,c in enumerate([1,z+z*z,z**3]) if k>=p)/(C*X*X*(1-r))
    return 1/sum((d+1-k)*b(k) for k in range(d+1))
def uniform(d):
    n=d+2
    M=range(n+1)
    y=[q**i for i in M]
    D=[prod((1-q**j) for j in range(1,i+1)) for i in M]
    P=[prod(1+2*x*y[i]*y[j] for j in M) for i in M]
    a=[q**((n-i)*(n-i+5)//2)*P[i]/(D[i]*D[n-i]) for i in M]
    L=sum(a[i]*a[j]/(1+2*x*y[i]*y[j]) for i in M for j in M)
    return x**3*(2*x)**n*q**(n*(n+5))/(768*L)
print('d   periodic minimum   uniform minimum')
for d in [2,3,4,5,8,16,32,64]:
    p=periodic(d)
    u=uniform(d)
    assert p>0 and u>0
    print(d,p.str(12),u.str(12))
n=d+2
leading=g*q**3*(1-r)*(1-1/T)**2/((1+z*z/T)*(1+z/T))
assert abs(p/(leading*(q*q/T)**d)-1) < A('1e-23')
# Finite product limits to 160 factors for asymptotic spot checking only.
ratio=prod(1-q**j for j in range(1,161))/prod(1+q**j for j in range(3,161))
assert abs(u/(x**3*(2*x)**n*q**(n*(n+5))/768*ratio**2)-1) < A('1e-23')
print('PASS normalized asymptotic checks at d=64 with 160 factors')
