"""Rational minimax brackets for a bounded additive binary shift.
Every result uses a pair of decision rules and priors with exact algebra.
Extrapolations of the shift and symmetry diagnostics use decimal arithmetic.
"""
from fractions import Fraction as Q
from math import isqrt
from decimal import Decimal as D, getcontext
if not __debug__:raise RuntimeError("enable assertions")

def binary(n,p,bits=120):
    q=1-p
    assert n>=2 and 0<p<1
    L=p.numerator;R=p.denominator-L;S=1<<bits
    def rows(t):
        b=[0,0]
        for j in range(1,n):
            r=t*S-R*b[j]**2
            if r<0:return None
            b.append(S-isqrt(r//L))
        return b
    # parameter t/(S*(L+R)), search for smallest feasible trial
    lo=-1;hi=S*L*R//(L+R)+1
    assert rows(hi)
    while hi-lo>1:
        t=(hi+lo)//2
        if rows(t):hi=t
        else:lo=t
    b=rows(hi)
    b[n]=S
    assert all(0<b[j]<S for j in range(2,n))
    risks=[R*b[j]**2+L*(S-b[j+1])**2 for j in range(1,n)]
    den=(L+R)*S*S
    # positive internal ratios define a matching prior at ANY chosen b.
    # Check Bayes lower bound directly on small grids.
    if n<=40:
        a=[0,Q(1)]
        for j in range(2,n):
            a.append(a[-1]*Q(L*(S-b[j]),R*b[j]))
        a.append(0)
        tot=sum(a)
        for j in range(1,n+1):
            assert p*a[j-1]/(p*a[j-1]+q*a[j])==Q(b[j],S)
        bay=sum(p*q*x*y/(p*x+q*y) for x,y in zip(a,a[1:]))/tot
        assert bay==sum(x*t for x,t in zip(a[1:],risks))/(den*tot)
        assert p*q-bay==(p*q)**2*sum((x-y)**2/(p*x+q*y) for x,y in zip(a,a[1:]))/tot
    low=Q(min(risks),den);up=Q(max(risks),den)
    assert 0<=low<=up<p*q and up-low<Q(1,10**24)
    return low,up

def d(x):return D(x.numerator)/D(x.denominator)
def endpoint(p,m=1024):
    # Diagnostic only, evaluates R on the critical left orbit.
    q=1-p;c=2*p*q
    x=-p;total=D(0)
    for _ in range(m):
        y=q-(q-(q/p)*(p+x)**2).sqrt()
        z=x+y
        total+=c/(c+(q-p)*z/2-(y-x)/2)-1+(q-p)/2*((c+q*z)/(c-p*z)).ln()
        x=y
    return total

def run():
    getcontext().prec=46
    pi=D('3.141592653589793238462643383279502884197169399')
    for p in [Q(1,10),Q(1,4),Q(2,5),Q(1,2)]:
        t=d(p);u=1-t
        sizes=(2,3,5,7,11,17,40,128,512,2048)
        shifts=[]
        for n in sizes:
            a,b=binary(n,p)
            f,g=binary(n,1-p)
            assert a<=g and f<=b
            if n>=128:
                shifts.append(2*pi*t*u/(t*u-d((a+b)/2)).sqrt()-n)
        v=1+endpoint(t)+endpoint(u)-(u-t)*(u/t).ln()
        print(p,'shift diagnostics',*(round(a,7) for a in shifts),'critical',round(v,7))
        assert abs(shifts[-1]-v)<D('.02')
    print('PASS 80 rational bounds including 56 direct posterior witnesses')
if __name__=='__main__':run()
