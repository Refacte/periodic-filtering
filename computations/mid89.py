'''Proof at rate 3/10 for B at least 13, small remaining budgets.
Run with Python -B -S beside low88.py. All comparisons use enclosures
or exact fractions, including the rate threshold above the band.'''
from low88 import R, I, T, check, lt, pos, inside, params, face, span, expneg
from fractions import Fraction as f

def verify():
    par=params(R(3,10))
    _,r,s,l,v,E,P,Q,q=par
    strips=[(3850,[66202966,69990070,68119097,68775993,68521898,68627097,68595242,68616346,68617024,68625005]),
            (3855,[66208636,69969104,68077163,68713205,68437800,68522157,68469199,68469369,68449273,68438571])]
    for step,table in strips:
        outer=step==3855
        t=R(step,10000)
        D=[q]+[R(x,10**9)*t**i for i,x in enumerate(table,1)]
        D.append(t*D[-1])
        for i in range(1,11):
            face(par,D[i],(-1)**(i+1),D[i-1]/D[i],D[i+1]/D[i],outer)
            lt(D[i],R(3,100))
        if not outer:inner=D
        else:
            for i in range(1,12):lt(inner[i],D[i])
        for sig in [-1,1]:
            for i in range(10):
                face(par,span(i*D[11]/10,(i+1)*D[11]/10),sig,1/t,t,outer)
    lt(D[11],R(2,10**6));lt(D[11]*t*t,R(3,10**7))
    lt(R(33137,10**5),s*R(385,1000));lt(R(74,100),r)
    print('PASS two fixed strips and both parities of both infinite tails')

    # Riccati propagation in the stationary scaling
    a=(1-l)**2/P+(1-v)**2/Q
    b=r*(l*l/P+v*v/Q)
    k=s*(l*(1-l)/P+v*(1-v)/Q)/(a+b)
    L=a/(a+b)
    xi=2*k/(1+(1-4*k*k).sqrt())
    err=R(5,100000)
    e=R(1)
    for _ in range(10):e=(err*(1+3*xi)+xi*k*e)/(1-k-3*err)
    lt(e,R(2,10000))
    w=xi+I(-T//5000,T//5000)
    inside(w/s,R(32,100),R(47,100))
    z=1+I(-T//100000,T//100000)
    c=r*r/2
    mask=[z,-z,c*z-1,1-c*z,-c,c]
    F=R(0);op=R(1)
    for val in mask:
        F+=op*val
        op=-op*(w/s)
    pos(F)
    rhs=[R(0)]*2+[val/s**i for i,val in enumerate(mask)]+[R(0)]*2
    dual=R(0)
    for i,x in enumerate(rhs):
        if not i:g=x;h=L
        else:
            g=x-k*g/h
            h=(1-L if i==len(rhs)-1 else R(1))-k*k/h
        pos(h)
        dual+=g*g/h
    lt(R(18,100),R(99,100)*F**2/dual)
    print('PASS normalized ratio, two buffers and lower price 0.18')
    check(f(99,100)*f(16,100)*f(74,100)**7*4*10**2>9*f(18,100))
    check(f(99,100)*f(32,100)*f(116,100)**2>f(99,1000)*f(40001,10000))
    for B in range(13,59):
        for K in range(2,9):
            n=B+K-1
            if n>59:continue
            price=f(18,100) if K==2 else f(99,1000)*f(74,100)**K
            Z=9**(K-1)*f(3,10)*f(49,10)*f(68,1000)**2*f(99411,100000)**(2*B)*price/f(372,10000)
            check(Z>f(205 if n<=30 else 172 if n<=45 else 145,1000))
    print('PASS lower bounds 0.205, 0.172, 0.145')

def fast():
    # J*lambda^2 on last band. sqrt(2) bracket by rational bounds.
    a=R(26,10)
    lo=R(70710678,10**8);hi=R(70710679,10**8)
    lt(2*lo**2,1);lt(1,2*hi**2)
    t=span(lo,hi)
    r=expneg(a/4)**4
    w=expneg(a*t/4)**4
    lt(r,R(75,1000));lt(2*(1+a*t)*w,1)
    lt(R(12,100),2*t-1-(1-2*w+r)/a)
    for n in range(1,60):
        bound=480 if n==1 else 290 if n<=13 else 186 if n<=30 else 156 if n<=45 else 131
        check((9*f(75,1000))**n*f(75,925)*f(73,100)/f(12,100)<f(bound,1000))
    print('PASS final band from 2.6 and all 59 upper thresholds')
if __name__=='__main__':
    verify()
    fast()
