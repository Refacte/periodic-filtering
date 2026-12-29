"""Projected intervals for G370. Offline postprocessor, no path generation.
Optional argument is a separate complete validated ledger directory in the 489/2351
format. Its entries can include unchanged observations. Validate the provenance
and physical branch independently. A self-reported ledger cannot establish them.
"""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import sys
from flint import arb as B, acb as C, ctx
from read135 import load, number, two
from docket134 import weight, need
assert __debug__
N,L,k=489,2351,370
def scale():
    r=B(59)/10**7
    w=(2*B.pi()**2)**k/(factorial(k-1)*B('4503063780.4878928094','1e-8'))
    return r,w/r**k

def intersect(a,b):
    need(a.overlaps(b))
    return a.intersection(b)

def check(d,e):
    need(list(d)==list(e)==list(range(245)))
    ctx.prec=6500
    r,gain=scale()
    nominal=B(0)
    earlier=B(0)
    merged=B(0)
    for i in d:
        phase=B(2*i)/N
        z=r*C(phase).exp_pi_i()
        row=-C(-k*phase).exp_pi_i()*(1-z).log()/(2*z)
        m=weight(i,N)
        def proposed(t):
            x,y,s=t
            need(s>0)
            p=C(number(x),number(y))
            need(p.is_exact() and abs(p)<2)
            y0=(row*p).real
            return y0,y0+B(0,number(s))
        orig,a=proposed(d[i])
        _,b=proposed(e[i])
        nominal+=m*orig
        earlier+=m*a
        merged+=m*intersect(a,b)
    nominal*=gain/N
    earlier*=gain/N
    merged*=gain/N
    need(nominal.rad()<B('1e-14'))
    need(B('6.74201689')<nominal<B('6.74201690'))
    print('direct normalized center, additive radius',nominal.str(13),earlier.rad().str(9))
    # Full cyclic convolution and direct transform enclosures have independent
    # rounding. Intersect both nominal and score intervals as a cross-check.
    for data in ([d] if d is e else [d,e]):
        v=two(data,N,6500)(k)
        r,gain=scale()
        if data is d:need((gain*v).overlaps(nominal))
        cost=sum(weight(i,N)*s for i,(_,_,s) in data.items())/N
        t=gain*v
        merged=intersect(merged,t+B(0,gain*number(cost)))
    # Symmetric .013 allowance includes the gauge, high aliases, held function
    # and spatial comparison, justified only for this order/degree/grid.
    box=merged+B(0,B('.013'))
    print('conditional score with .013 fixed allowance',box.str(9,more=True))
    print('strict score test',bool(box>0),'forecast test',bool(box>B('.047')*B('1.000001')*349/373))
    return box
if __name__=='__main__':
    need(len(sys.argv) in (1,2))
    data=load(N,L,Path('circle134'))
    if len(sys.argv)==1:
        result=check(data,data)
        assert result.contains(0)
        # A mismatched position must never be silently intersected.
        alt=dict(data)
        alt[0]=(F(0),F(0),data[0][2])
        try:check(data,alt)
        except ValueError:pass
        else:raise AssertionError('inconsistent input accepted')
        print('PASS original-only readout inconclusive, incompatible position rejected')
    else:
        print('External branch, execution and physical checks are separate prerequisites')
        check(data,load(N,L,Path(sys.argv[1])))
