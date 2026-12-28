"""Independent identities and conservative scalar guards for Sections 718-722."""
from math import comb,factorial,prod
from fractions import Fraction as Q
from flint import arb as R,ctx
if not __debug__:raise ValueError
ctx.prec=160
def fall(x,n):return prod(range(x-n+1,x+1))
# Identities checked at integer points beyond the degree after clearing denominators.
for m in range(100,114):
    assert fall(m+1,12)==(m+1)*fall(m,11)
    assert Q(1,m-11)-Q(1,m-13)==Q(-2,(m-11)*(m-13))
    for s in range(1,8):
        # G = u^(11+s)/(11+s), W after twelve derivatives.
        assert Q(fall(11+s,12),11+s)==Q(factorial(s+10),factorial(s-1))
        assert Q((m+1)*fall(m,11)*factorial(10+s),fall(m+1,12+s))==Q(factorial(10+s),fall(m-11,s))
print('PASS parity moment normalization, integration and signed reciprocal')
# log Taylor majorants in base 10, beginning at s=4
assert 350+35003*15<526000
assert factorial(14)*2<10**20
assert 5*10**35003*2<10**180000
assert 526020<180000*3 and 526020<300000*2
assert 5340-1>5000 and 5342+740000*Q(1,10**6)+10**8*Q(1,10**12)+1<6000
assert 740000+10**8*Q(1,10**6)+1<10**6
print('PASS distinct W and derivative radii')
# m>=K*-2; k=m+1; log(k)<=sqrt(k), sqrt(k)/m <2r^2.
# del=2^-235, k*del > 1020 Y*, 1/D<del, D < m/16.
assert 2**10>1020 and 2**13*20*16<2**244
assert Q(202,1020)+Q(1,4)<Q(1,2)
assert 2*1000*16<10**300000
assert 2**235<10**180000
assert Q(1,16)+Q(3,8)<Q(1,2)
assert Q(1,4)-Q(1,5)>Q(1,100)
# beta error bound using m-14>=m/2, m>=1000
assert 10**6*(4*8+6*16*Q(1,1000))+1<9*10**7
assert 9*10**7+2*5342*26<10**8
print('PASS outer and endpoint slacks, beta and difference budgets')
# moment vectors: interpolation on z interval, adverse interval, independent errors
assert R(4800).log()<9
assert R(3).log()>1
assert 2*2*2*2*3==48
for n in range(1,201):
    assert sum(comb(n,i) for i in range(n+1))==2**n
    assert (8*(n+1))**n<=48**n*factorial(n)
assert Q(1,50)+Q(9,1000)+Q(1,100)<Q(1,20)
assert Q(3,8)-Q(1,1000)>Q(1,3)
assert 2*R(10).log()<5
assert 450001*30*2**235<1000*10**180000
assert Q(1,5)-Q(1,30)==Q(1,6)
print('PASS growing moment window, scaled coefficient and outer costs')
