"""Adversarial checks on the rounded bridge and shortened grid.

Run in Notes with assertions enabled and python-flint installed. None of
the brackets are validated by comparing to a second inverse solver. The
finite direct orbit checks prove strict inequalities at both endpoints.
"""
from fractions import Fraction as Q
from flint import arb, ctx
from bridge import bridge, compressed, coefficients, update, circle, _exp
from brisk import brisk, compressed as compact

if not __debug__:
    raise RuntimeError("Enable Python assertions")


def ball(q):
    q=Q(q)
    return arb(q.numerator)/q.denominator


def sign(r,n,b,low,high,e=0):
    assert 0<low<=high<=low*(1+Q(1,1<<b))
    # Equation (1) of Inverse. Add enough levels to separate endpoints
    # via y/2 <= exp(2^s G) <= y/2 + 1. Retain large exponents in arb.
    s=max(1,n+r.denominator.bit_length()-r.numerator.bit_length()+(b+80).bit_length()+2)
    ctx.prec=b+192+r.numerator.bit_length()+r.denominator.bit_length()
    target=2*(ball(r)*arb(2)**(s-n)).exp()
    def direct(v):
        p=(1+ball(v)*arb(2)**e)/2
        y=p
        for _ in range(1,s):
            y=y*y/2+p
        return y
    assert direct(low)+2<target
    assert target<direct(high)


def smaller(t,J,b):
    n=J.bit_length()
    p=max(1,b+7-n)
    m=(p+13)//2
    N=10*m
    assert J>=32*N
    def cost(d):
        return 2*(J+18*N**3)+30*(d+N+32)*N**2+1000*(J+N+1)
    old=b+2*n+8*(b+n).bit_length()+70
    D=max(17,b+12,p+9+cost(old).bit_length())
    assert D<=old and (cost(D)<<(p+9))<1<<D
    H=1<<D
    pi=circle(D)
    k=(D-1).bit_length()
    seed=int(2*H*_exp(t*(1<<k),D))
    terms=coefficients(m,D)
    s=(J**3//(2048*N**3+256*J)).bit_length()-1
    L=J*H
    for _ in range((p+4+s-1)//s):
        L=update(L,J,D,m,terms,pi,seed,k)
    r=1<<(D-p)
    a=Q(2*(pi-32),min((J+3)*H,L+r))**2
    c=Q(2*(pi+32),max(J*H,L-r))**2
    sign(t,J,b,a,c)
    return old,D


def run():
    counts={}
    reduced=[]
    for j,b in ((20,1),(20,134),(2239,6),(2240,6),(2241,9),(9599,54),
                (9600,54),(9601,54),(8192,54),(9999,66),(16384,39)):
        for t in (Q(1),1+Q(1,2**101),Q(5,3),2-Q(1,2**101),Q(2)):
            stats={}
            l,u=bridge(t,j,b,stats)
            sign(t,j,b,l,u)
            br=stats['branch']
            counts[br]=counts.get(br,0)+1
            if br!='direct':reduced.append(smaller(t,j,b))
    print('Old grid',counts,'shorter-grid checks',len(reduced),'bits saved',
          min(a-b for a,b in reduced),max(a-b for a,b in reduced))
    secant={}
    for j,b in ((20,1),(2240,6),(2240,14),(3840,17),(8192,54),(9600,54),
                (9601,54),(16384,39),(25600,156),(40960,253)):
        for t in (Q(1),1+Q(1,2**101),Q(5,3),2-Q(1,2**101),Q(2)):
            stats={}
            l,u=brisk(t,j,b,stats)
            sign(t,j,b,l,u)
            br=stats['branch']
            secant[br]=secant.get(br,0)+1
            if br=='secant':
                w=stats['widths']
                assert all(a>b0>=0 for a,b0 in zip(w,w[1:]))
    print('Secant implementation',secant)
    assert set(secant)=={'secant','direct','elementary'}
    special=0
    for r,n,b in [(Q(1,2**31),0,61),(Q(1,2**19),0,45),
                  (Q(1,2**20),0,45),(Q(1,2**20)-Q(1,2**130),0,41),
                  (Q(1,2**20)+Q(1,2**130),0,41),
                  (Q(2**138+1,7),11,68),(Q(1),0,4),(Q(1),8,64)]:
        sign(r,n,b,*compressed(r,n,b))
        sign(r,n,b,*compact(r,n,b))
        special+=2
    for b in (1,24,93):
        for eps in (-1,0,1):
            r=Q(b+16,2)+Q(eps,2**140)
            sign(r,0,b,*compressed(r,0,b))
            sign(r,0,b,*compact(r,0,b))
            special+=2
    print('PASS',sum(counts.values())+sum(secant.values())+len(reduced)+special,
          'strict two-sided direct orbit certificates, including',special,'compressed tests')


if __name__=='__main__':
    run()
