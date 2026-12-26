'''Independent upper bound from switch values and one-sided slopes.
No imports from the main checker. All inequalities use rational arithmetic.'''
from fractions import Fraction as F
from pathlib import Path
import json

def check(t):
    if not t: raise ArithmeticError('invalid switch or enclosure')

def exp_bounds(x):
    check(0<=x<=1)
    term=F(1);s=term
    for i in range(1,19):
        term=-term*x/i
        s+=term
    return s-term,s

def rounded(x):
    a,b=exp_bounds(x)
    k=2**300
    check(round(k*(a-F(2,2**336)))==round(k*b))
    return F(round(k*a),k)

def test(n):
    lam=F(1,10**6)
    z,v=[list(map(F,row)) for row in json.loads(Path('cases84','join'+str(n)+'.json').read_text())]
    check(z[0]==0 and len(z)==len(v)==n+1)
    v.append(v[-1])
    dy=lambda x:F(round(x*2**300),2**300)
    A=[dy(rounded(lam*j)*(1/lam-lam*u)) for j,u in enumerate(z)]
    q=rounded(lam);A.append(A[-1]*q)
    check(0<q<1 and A[0]*lam==1)
    # Linear interpolation of A gives the future-tap sum, by telescoping.
    taps=[1+A[1]-A[0]]+[A[j-1]-2*A[j]+A[j+1] for j in range(1,n+1)]
    check(min(taps)>F(383,10**9) and A[n]*(1-q)**2>F(999,10**9))
    U=F(0)
    for j in range(n+1):
        u,w=v[j:j+2]
        d=A[j+1]-A[j]
        m=(1+u-w)/2
        a=F(1,2)-(u+w)/(4*m)-m/2;b=a+m
        check(0<=a<b<=1 and u+1-2*m==w and u+F(1,2)-(1-a)**2+(1-b)**2==0)
        def value(t):
            lo,hi=exp_bounds(lam*(j+t))
            y=A[j]+d*t
            return lo/lam-y,hi/lam-y,-hi-d,-lo-d
        left=value(a);right=value(b);mid=value((a+b)/2)
        check(mid[1]<0 and left[3]<0 and right[2]>0)
        # Integral of twice a positive affine cap is height squared
        # divided by slope magnitude, also an upper bound if truncated.
        cell=max(0,-left[0])**2/(-left[3])+max(0,-right[0])**2/right[2]
        for end,t,direction in ((left,a,1),(right,b,-1)):
            if end[1]>0:
                width=(b-a)/2
                # A nearby negative point makes a steeper secant.
                while width>F(1,10**6) and value(t+direction*width/2)[1]<0:
                    width/=2
                y=value(t+direction*width)[1]
                check(y<0)
                cell+=end[1]**2*width/(end[1]-y)
        U+=cell if j<n else cell/(1-q)
    # Kernel defect is 2-Lipschitz. Sum the discrepancy of the geometric
    # modes exactly in l1, bounding the integral of exp(-lam*t) by one.
    lo,hi=exp_bounds(lam)
    U+=2*max(abs(lo-q),abs(hi-q))/(lam*(1-q)*(1-hi))
    # R >= lambda/(exp(lambda)-1)/32 >= (1-lambda)/32
    rel=32*U/(1-lam)
    b=10**30
    print(n,str(-((-rel*b)//1))+'e-30',flush=True)
    return rel

if __name__=='__main__':
    print('B relative_upper')
    for n in (4,8,12,16,20):
        rel=test(n)
    check(rel<F(134,10**27))
    print('PASS all positive finite taps and geometric tails, cap bounds for any width')
