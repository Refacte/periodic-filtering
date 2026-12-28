"""Finite rational checks of the limiting functions in Sections 464--471.
Independent routes through complex argument substitution reduced to real series.
"""
from fractions import Fraction as Q
from math import factorial as fac

def mul(u,v,n):
    return [sum(u[i]*v[k-i] for i in range(k+1)) for k in range(n+1)]
def inv(u,n):
    v=[1/u[0]]
    for k in range(1,n+1):
        v.append(-sum(u[i]*v[k-i] for i in range(1,k+1))/u[0])
    return v
def root(u,n):
    assert u[0]==1
    v=[Q(1)]
    for k in range(1,n+1):
        v.append((u[k]-sum(v[i]*v[k-i] for i in range(1,k)))/2)
    return v

def main():
    n=60
    m=2*n+1
    g=[Q(1,fac(k+1)) for k in range(m+1)]
    G=inv(g,m)
    f=root(G,m)
    assert f[1]==Q(-1,4) and G[1]==Q(-1,2)
    sin=[Q((-1)**j,4**(2*j)*fac(2*j+1)) for j in range(n+1)]
    cos=[Q((-1)**j,4**(2*j)*fac(2*j)) for j in range(n+1)]
    factor=root(mul(sin,inv(cos,n),n),n)
    # Compare the odd part and even part after substitution z -> i z.
    for j in range(n+1):
        assert (-1)**j*f[2*j+1]==-factor[j]/4 < 0
    for j in range(1,n+1):
        assert (-1)**j*G[2*j]<0 and G[2*j+1]==0
    # 1/(2 pi) < 1/(2*3.14159). A small rational margin test.
    tau_upper=Q(50000,314159)
    for j in range(1,n+1):
        assert factor[j] >= tau_upper**(2*j)/(4*j)
    print('PASS 61 odd identities, 60 one-sided bounds and 60 reciprocal sign pairs')
    # Substitute exact rational hyperbolic identities; exponentials are not evaluated.
    for j in range(1,100):
        c=Q(j,100);a=2*c/(1+c*c);s2=c*c/(1-c*c)
        assert a*(c+1/c)-1==1
        coef=a/s2*(a/c-1)+1/c-a/s2-c
        assert coef==(c-a)**2/(c*s2)>0
    print('PASS 99 rational tests of the exceptional projection coefficient')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    main()

