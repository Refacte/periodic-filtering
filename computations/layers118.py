"""Exact regression cases for 174-175 and the last scalar comparisons in 173,177."""
from fractions import Fraction as F
from math import factorial
from flint import arb as B,ctx
if not __debug__:raise ValueError
ctx.prec=380
# No fractional power of ten below is obtained from a float.
d=V=F('1e-46')
A=10**9*V**2+F('1e-88')
L=2*10**9*V+F('1e-80')
A0=10**20*(3*V+d)**2+F('1e-88')
rho=F('2e-52')
E=F('1e-57')
E0=3*(F('4e-93')+F('1e-76')+5*d*d)
assert E0<F('4e-76') and E0+9*F('1e-58')<E
assert 190000*F('4e-67')+130000000*F('2e-68')<F('2.7e-60')
assert F('2.7e-60')+F('.09')*d+rho<V
assert 190000*E+130000000*A<rho and 130000000*L<F('3e-29')
fold=8*(F('4e-80')+10*F('1e-80')+10*rho+A0)
assert fold<F('1.61e-50') and 2*fold/d<F('.00033')
def project(e):return 70000000*A+70000*e+F('.501')*8*A0
assert project(E)<F('7.01e-53')
assert project(E0)<F('1e-69')
h,k=F('1e-61'),F('1e-60')
assert 12*(h+k)<F('1e-58') and h/k*70000==7000 and 58000-7001>50000
for j,low,high,scale,goal,cap in [(228,3*10**671,31*10**670,h,10**615,22*10**618),
                                    (229,10**674,12*10**673,k,4*10**618,85*10**620)]:
    w=(2*B.pi()**2)**j*2**(12*j)*(j-1)*(j-2)
    w/=factorial(j-1)*227*226*B('4503063780.4878928094','1e-8')
    assert low<w<high
    assert high*project(E)+10**440+40<cap
    assert (F(10**440+40,low)+project(E0))/scale<1
    assert 50000*scale*low>goal
    print('PASS',j,'direct cap and rectangle scaling')
# Exact jet arithmetic modulo z^230. Dense signed tests with an independent
# coefficientwise implicit recurrence. A has constant 1.
N=230
def poly(seq):return (list(seq)+[0]*N)[:N]
def add(*vs):return [sum(t) for t in zip(*vs)]
def mul(v,w):
    out=[0]*N
    for i,c in enumerate(v):
        if c:
            for j in range(N-i):out[i+j]+=c*w[j]
    return out
def solve(A,rhs):
    out=[]
    for i,v in enumerate(rhs):out.append(v-sum(out[i-j]*A[j] for j in range(1,i+1)))
    return out
def order(v):return next((i for i,c in enumerate(v) if c),N)
def mono(i):return poly([0]*i+[1])
def adjust(i,t):
    return poly([0]*i+[(a*a+3*t*a+t*t+2)%7-3 for a in range(N-i)])
for t in range(1,8):
    M=adjust(0,t);M[0]=1
    Q=adjust(0,t+1);C=adjust(0,t+2);W=adjust(0,t+3)
    rhs=adjust(63,t+4)
    a=solve(poly(M[:167]),rhs)
    b=solve(poly(M[:167]),mul(poly(Q[:104]),mul(a,a)))
    ab=mul(poly(Q[:104]),mul(a,b))
    c=solve(poly(M[:167]),add(ab,ab,mul(poly(C[:41]),mul(a,mul(a,a)))))
    assert order(a)>=63 and order(b)>=126 and order(c)>=189
    x=add(a,b,c)
    x2=mul(x,x);x3=mul(x,x2)
    assert mul(M,x)==add(rhs,mul(Q,x2),mul(C,x3),mul(W,mul(x2,x2)))
    # Transposed inverse for each requested coefficient.
    for j in [228,229]:
        dual=solve(M,mono(N-1-j))[::-1]
        w=add(ab,ab,mul(C,mul(a,mul(a,a))))
        assert c[j]==sum(a1*a2 for a1,a2 in zip(dual,w))
print('PASS seven signed cubic corrections, fourth powers, two exact transposed rows each')
a=mono(63);m=add(mono(0),mono(39))
step=lambda u:add(a,mul(m,mul(u,u)))
x=step(a);y=step(x)
assert x[228]==0 and y[228]==4 and y==step(y)
assert order(mul(mul(mono(57),mono(57)),mul(mono(57),mono(57))))==228
assert order(mul(mul(mono(58),mono(58)),mul(mono(58),mono(58))))==230
for deg,top in [(1,166),(2,103),(3,40)]:
    assert mul(mono(top),mono(deg*63))[229]==1
print('PASS omitted third step changes slot 228 by four, order 57 fails, 58 suffices, top slots active')
