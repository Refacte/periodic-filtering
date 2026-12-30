"""Independent high-precision stress tests. Diagnostics, not enclosures."""
from decimal import Decimal as R, getcontext
from itertools import product
from math import factorial
getcontext().prec=130
zero=R(0);one=R(1)
q=R(3)/32
def phi(a):
    return min(a*a,abs(a))
def cell(x,y):
    # Integrate the signed quadratic between consecutive roots.
    b=y-x-one/2
    c=q+x
    disc=b*b-2*c
    pts=[zero,one]
    if disc>=0:
        for t in (-b-disc.sqrt(),-b+disc.sqrt()):
            if 0<t<1:pts.append(t)
    pts.sort()
    def primitive(t):
        return t*(c+t*(b/2+t/6))
    return sum(abs(primitive(v)-primitive(u)) for u,v in zip(pts,pts[1:]))
a=[zero,one/64,one/32,q,one/8,one/4,one/2,one,2*one]
a.extend(one.scaleb(i) for i in [-40,-30,-20,-10,-7,-4,-3,-2,-1,1,3,7,12,20,30])
for x in [one,q,one/32]:
    for dx in [one.scaleb(-32),one.scaleb(-6)]:a.extend([x+dx,x-dx])
a=sorted(set(a+[-x for x in a]))
C=cell(0*one,0*one)
assert abs(C-one/32)<R('1e-115')
ratios=[]
for x,y in product(a,repeat=2):
    if not (x or y):continue
    ratio=(cell(x,y)-C)/(phi(x)+phi(y))
    assert one/128<=ratio<=256,(x,y,ratio)
    ratios.append(ratio)
print('constant-cell ratios',len(ratios),'min',f'{min(ratios):.10f}','max',f'{max(ratios):.10f}')
# The class includes exponentially fast and tiny rates. Verify scale-normalized
# geometric estimates without exponentiating large positive numbers.
N=131072
for k,rate in product([2,N,N+1,27300000-1,27300000,2**50],
                      [R('1e-45'),R('1e-12'),one/N,one/N+R('1e-18'),one/4,one,2*one,100*one]):
    assert (rate*k)**4*(-(k-1)*rate).exp()<=384
    if rate>one/N:
        assert R(k)**4*(-(k-1)*rate).exp()<=384*N**4
        assert R(k)**4*(-4*k*rate).exp()<=24*N**4
for k in [27300000,2**25,10**8,10**12]:
    assert 4*R(k).ln()+k*(1-one/394753).ln()<0
assert 4*R(N).ln()+N*(1-one/394753).ln()>0
assert 4*R(27000000).ln()+27000000*(1-one/394753).ln()>0
# Independently test the 8th degree bound in the printed proof.
def tri(j):return R(2**(j+2)-2)/((j+1)*(j+2))
def binom(n,t):return factorial(n)//(factorial(t)*factorial(n-t))
def value(k):
    c=[R(z)/R(k)**i for i,z in enumerate((35,-84,70,-20))]
    q=sum(m*2**(4+i) for i,m in enumerate(c))
    return sum(m*sum(one/4**j/factorial(j)*sum(binom(j,t)*(-1)**t*2**(j-t)*tri(4+i+t)
        for t in range(j+1)) for j in range(9)) for i,m in enumerate(c))/q
assert value(7)>R('.189')
assert value(8)+2*(one/2)**9/factorial(9)<R('.183')
print('PASS stress comparisons, including failed contraction tests at 131072 and 27000000')
