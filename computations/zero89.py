"""Exact support tests at lambda=3/10. Run Python -B -S beside low88.py."""
from low88 import R, I, expneg, T, lt, pos, unit, check, params
import json
from pathlib import Path

a = R(3,10)
_,r,s,l,v,E,P,Q,q=params(a)
b=10**11

def F(t):
    return (1+(r-1)*t-expneg(a*t))/(a*a)

def primitive(t):
    return (t+(r-1)*t*t/2+(expneg(a*t)-1)/a)/(a*a)

def signed(u,v):
    return 2*(primitive(v)-primitive(u))-primitive(R(1))

def upper(x,y,first):
    def kernel(t):return (1-t)*x+r*t*y-F(t)
    lo,hi=R(0),R(1)
    mid=R(1,2)
    lt(kernel(mid),0)
    if first:
        check(x.a==x.b==0)
        u=lo
    else:
        pos(kernel(lo))
        h=mid
        for _ in range(38):
            m=(lo+h)/2
            if kernel(m).a>0:lo=m
            else:lt(kernel(m),0);h=m
        u=lo
    pos(kernel(hi))
    for _ in range(38):
        m=(mid+hi)/2
        if kernel(m).a>0:hi=m
        else:lt(kernel(m),0);mid=m
    v=hi
    # Each misplaced switch costs at most squared interval length times max slope.
    return signed(u,v)+x*(R(1,2)-(v-u)*(2-v-u))+r*y*(R(1,2)-(v-u)*(v+u))+R(4,2**76)

def base(xs):
    X=[R(0)]+[R(x,b) for x in xs]
    for x in X:
        lt(x,r/(2*(1+r)));check(x.a>=0)
    price=sum(r**i*upper(x,y,i==0) for i,(x,y) in enumerate(zip(X,X[1:])))
    price+=r**(len(X)-1)/(1-r)*upper(X[-1],X[-1],False)
    return a*price

def support(row,G):
    # Last listed right moment is followed by the stationary moment.
    u=l
    v=u+R(1,2)
    rr=[R(x,b) for x in row]+[R(1,4)-u]
    price=r**len(rr)/(1-r)*signed(u,v)
    check(max(G)<len(rr))
    for j,right in enumerate(rr):
        if not j:u=R(0);v=(R(1,2)-right).sqrt()
        else:
            left=G.get(j,R(0))-rr[j-1]
            width=(1-right-left)/2
            pos(width)
            add=(R(1,2)-right)/width
            u=(add-width)/2
            v=(add+width)/2
            unit(u)
        unit(v)
        lt(u,v)
        price+=r**j*signed(u,v)
    return a*price

def verify():
    xs,far,blocks=json.loads(Path(__file__).with_name('zero89.json').read_text())
    check(len(xs)==23 and len(far)==20)
    R0=base(xs)
    pos(R0)
    lt(R0,R(372,10000))
    t=R(1,5)
    away=[None]
    for j,(lower,upper) in enumerate(far,1):
        away.append([support(lower,{j:-t}),support(upper,{j:t})+a*r**j*t/4])
    check(len(blocks)==13)
    w=1-a*a/4
    least=[10**12]*7
    for j,block in enumerate(blocks):
        check(len(block)==7)
        out=[]
        for K,(z,rows) in enumerate(block,2):
            z=R(z,b)
            check(len(rows)==2)
            tests=away[j+K]+(away[j] if j else [])
            for row,v in zip(rows,(w,1/w)):
                G={}
                for p in range(4 if K==2 and j>0 else 1):
                    i=j+p*K
                    c=z*R(4,5)**p
                    for idx,coef in [(i,-c*v*r**(K+1)),(i+1,c*v*r**K),(i+K,c*r),(i+K+1,-c)]:
                        G[idx]=G.get(idx,R(0))+coef
                tests.append(support(row,G))
            bound=R(53 if j==0 else 32,100)
            for p in tests:lt(R0*(1+bound/9**(j+K-1)),p)
            out.append(min(((p/R0-1)*9**(j+K-1)*1000).a//T for p in tests))
        least=[min(x,y) for x,y in zip(least,out)]
        print('PASS B =',j,'thousandths of scaled lower price for K=2..8',out)
    print('PASS 91 pairs, minima in thousandths',least)
def long_stride():
    a=R(1,5)
    _,r,s,l,v,E,P,Q,q=params(a)
    A=(1-l)**2/P+(1-v)**2/Q
    C=r*(l*l/P+v*v/Q)
    D=s*(l*(1-l)/P+v*(1-v)/Q)
    k=D/(A+C)
    mu=2*k/(s*(1+(1-4*k*k).sqrt()))
    lt(mu,R(37,100))
    lt(R(8,10),r);lt(r,R(82,100))
    lt(R(112,1000),(1+r-2*s)/(2*a*a))
    # Power comparisons with exact integers. All exponents below are nonnegative.
    from fractions import Fraction as f
    t=f(36734,100000)
    check(f(18,100)*f(137,100)*f(37,100)**9*(f(37,100)/t)**59<f(5,100000))
    check(f(13,1000)*t**2<f(2,1000))
    for B in range(60):
        j=max(2,B)
        d=f(13,1000)*t**j
        check(9**(B+8)*2*f(8,10)**(j+9)*f(25,1000)*d**2>f(53,100))
    print('PASS all 60 prefix lengths, geometric comparison from K = 9')

if __name__=='__main__':
    verify()
    long_stride()
