"""Check interpolation and the lower witnesses in Sections 500-502.
Chebyshev recursion vs closed products. Exact rational arithmetic.
"""
from fractions import Fraction as F
from math import comb,factorial as fac
def product(j,i):
    if i>j:return 0
    a=1
    for k in range(i):a*=4*(j*j-k*k)
    assert a%fac(2*i)==0
    return (-1)**i*a//fac(2*i)
old,now=[1],[1,-2]
for j in range(1,181):
    assert now==[product(j,k) for k in range(j+1)]
    ext=now+[0]
    nxt=[2*ext[k]-(4*ext[k-1] if k else 0)-(old[k] if k<len(old) else 0) for k in range(j+2)]
    old,now=now,nxt
print('PASS Chebyshev polynomials through degree 180, all coefficients')
# Substitute v=y/(1+y) via (1+y)T_{m+1}=2(1-y)T_m-(1+y)T_{m-1}.
n=51
old=[1]+[0]*n
now=[1]+[2*(-1)**i for i in range(1,n+1)]
count=0
for j in range(1,103):
    nxt=[]
    for i in range(n+1):
        if i and 2*i<=j:
            coeff=sum(product(j,k)*(-1)**(i-k)*comb(i-1,k-1) for k in range(1,i+1))
            assert coeff==now[i]
            assert (-1)**i*coeff*j**i>=F(3*j**3,4*i*i)**i
            count+=1
        val=2*now[i]-old[i]
        if i:val-=2*now[i-1]+old[i-1]+nxt[-1]
        nxt.append(val)
    old,now=now,nxt
print('PASS',count,'rational-substitution coefficients and lower bounds')
# Exact orthogonality at all degrees by reducing the quadrature sum mod z^(2m)+1,
# with z=e^(i*pi/(2m)) and the symmetric completion of the node set.
for m in range(2,47):
    for k in range(1,2*m):
        s=[0]*(2*m)
        for j in range(1,2*m+1):
            d,r=divmod(k*(2*j-1),2*m)
            s[r]+=(-1)**d
        # Multiply by 1-z^(2k), nonzero at the primitive root for this k.
        t=s.copy()
        for r,b in enumerate(s):
            d,l=divmod(r+2*k,2*m)
            t[l]-=(-1)**d*b
        assert not any(t) and (2*k)%(4*m)!=0
print('PASS geometric sums on Chebyshev grids 2-46')
