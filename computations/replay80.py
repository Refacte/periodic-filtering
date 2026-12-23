"""Recheck edition 80. Run with python -B replay80.py."""
from fractions import Fraction as F
from itertools import product
from dense80 import (Problem, Proposal, enclosure, baseline, profile, retract,
                     check, Box, box, swift, wide)
from inverse76 import root
from bank80 import rational_plan, certified_blocks, plan
from posterior80 import drop,cert,propose
from periodic80 import Periodic
import periodic79

def agree(x,y):check(max(x.l,y.l)<=min(x.r,y.r))
def exp(t):return swift(box(t),290)

def old_phi(z):
    r=root(F(3),290)
    return 2*(r-F(5,4))/(3*z)+(-1+2*exp(z/r)-2*exp(13*z/12)/(1+exp(z/2)))/z**2

def constants():
    for z,c,L0 in [(F('4.8'),F(13,4),F('.44')),(F('6.5'),F(15,4),F('.61')),(F(8),F(5),F('.72'))]:
        t=exp(z/4)
        L=(1-exp(z))*(1-t)*(1-t)/(1+t*t)
        U=z*(1+exp(z))/2-(1-exp(z))
        check(U.r<c*L.l and L.l>L0)
    check((1/exp(1)/2).r<F(13,4)*F('.44'))
    for C,l,r,y in [(F(5),F('.6359'),F('.6360'),F('3.5')),
                    (F(8,3),F('.6532'),F('.6533'),F('2.26'))]:
        def d(x):return C-C*x+(F(1,2)-C)*x*x
        check(d(l)>0>d(r))
        check(((1-l+r*r/2+C*r*(1-l))/exp(r)).r<y)
    check(F(1921,50688)==(F(25,352)+F(1,16))*F(13,48)+F(1,576)<F(1,24))
    check(F(1,12)+F(5,24)**2/(4*F(19,48))<F(1,8))
    check(F(7573,10800)+F(187,360)**2*F(15,4)<2)
    print('PASS dense shape and quadratic comparison constants')

def dense():
    count=0
    for m in range(1,7):
        a=[(i+t)/m for i in range(m) for t in [F(),F(2,3)]]
        for i in [-20,-15,-10,-6,-4,-3,-2,-1,0,1,2,3,4,6,8,10]:
            l=F(2)**i
            v,_,_=baseline(a,0,[(1,l)])
            phi=old_phi(l/m)/m**2
            check(0<v.l<=phi.l<=phi.r<=v.r)
            count+=1
    print('PASS direct shape bounds vs independent two-phase formula',count)
    v,y,t=baseline([0,'1e-8'],'1e-6',[(1,'1e6')])
    check(y.r<F('9.901e-13') and v.l>F('3.95999e-7') and v.r<F('4.95024e-7'))
    check(t[F('1e-8')].l>399000*y.r)
    print('PASS rare initial tilt factor above 399000')
    for m in range(1,25):
        a=[F(i,m) for i in range(m)]
        for D in [0,1]:
            z=Problem(a,D,4).solve().value
            check(z.l<=F(1,32*m*m)<=z.r and wide(z)<F('1e-24'))
    for i in range(1,128):
        a=F(i,128);s=min(a,1-a)
        y=(F(1,32)-s*s/8 if s<=F(3,8) else F(1,128)+3*(F(1,2)-s)**2/8)
        for D in [0,1]:
            z=Problem([0,a],D,4).solve().value
            check(z.l<=y<=z.r and wide(z)<F('1e-24'))
    print('PASS 302 analytic periodic optima including the breakpoint')
    for a in [[0,'.01','.03'],[0,'.02','.99']]:
        z=Problem(a,'1e-4',4).solve().value
        check(z.l<=F('.0311375')<=z.r and wide(z)<F('1e-24'))
        y=Problem(a,0,256).solve().value
        check(y.r<F('.029613'))
    print('PASS cluster saturation and wrapped orientation')
    a=[0,'.01','.23','.45','.91']
    B=[(1,'1e-10')]
    old=periodic79.posterior(B,0,'1e-10',a,lengths=[4])
    check(old.value.l==0)
    z,c=enclosure(a,0,B,128)
    check(z.l>F('.0051454') and z.r<F('.0051456') and wide(z)<F('9.30e-8'))
    verify,_=enclosure(a,0,B,128,witnesses=[c[0].witness])
    agree(z,verify)
    print('PASS collapsed former lower endpoint, dense width below 1e-7')
    for D in [0,'0.001','1/8',3]:
        for B in [[(1,'0.05')],[('.3','.5'),('.7','4')]]:
            for j in (8,16,32):
                z,x=enclosure(a,D,B,j,2)
                check(z.l>0)
                for k,y in enumerate(x):
                    check(wide(y.value)<F(3,100))
                    check(0<y.scale<=1)
                zz,_=enclosure(a,D,B,j,2,witnesses=[v.witness for v in x])
                agree(z,zz)
                if j>8:agree(prev,z)
                prev=z
    print('PASS 24 coupled prefix and period enclosures with rational rechecks')
    for z in (F(1,1000),F(1,4),F(2),F(5)):
        b,_=enclosure([0,'2/3'],0,[(1,z)],16,5)
        v=old_phi(z)
        check(b.l<=v.l<=v.r<=b.r)
    print('PASS coupled enclosures vs independent radii')
    p=Problem([0,'1e-12','1/3','.99'],'.01',8)
    v=p.verify(Proposal([0,-1,2,3],[2,-4,8,12],[0]*4))
    check(0<v.scale<F('1e-20'))
    print('PASS adversarial retraction for small samples and corrupted velocities')

def banks():
    B=[(F(1,4),s) for s in ['1e-30','1e-20','1e-10','1e-4']]
    o=cert(B,0,propose(B,32,150),precision=150)
    z=certified_blocks(B,0,32,2,precision=150)
    agree(z.value,o.value)
    check(len(z.blocks)<=12 and wide(z.value)<F('6.84e-17'))
    check(wide(o.value)>53000*wide(z.value))
    check(len(z.blocks)==12 and sum(x for x,u in z.blocks)>257*10**19)
    check(F('3.65e-12')<wide(o.value)<F('3.66e-12'))
    print('PASS four rates, 32 prefix cells, at most 12 transitions, width below 6.84e-17')
    L=[(F(1,2),1),(F(1,2),'.1')]
    v,bl,p,J=rational_plan(L,0,5)
    check(any(k==0 for k,t in bl))
    z=cert(L,0,propose(L,6,terminal=v),blocks=bl)
    agree(z.value,cert(L,0,propose(L,6)).value)
    for rates in [['1','1/10','1/2'],['1/20','1/10','1/10','1/4'],
                  ['.5','.500000000000000000000000001']]:
        B=[(F(1,len(rates)),r) for r in rates]
        r=len(set(rates))
        for n in [0,5]:
            for K in (1,3):
                v,b,p,J=rational_plan(B,n,K)
                seq=[v]+[s for j,s in b]
                check(len(b)<=2*K*(r-1) and seq==sorted(seq) and -F(1,16)<=v<=seq[-1]<=0)
    print('PASS consecutive bridges, repeated and near-coincident rates')
    B=[(F(1,4),x) for x in ['.5',2,10,40]]
    v,bl=plan(B,2,4)
    check(len(bl)<=24)
    z=cert(B,0,propose(B,6,terminal=v),blocks=bl)
    agree(z.value,cert(B,0,propose(B,6)).value)
    print('PASS trial and explicit enclosure beyond the rate cap')

def comparison():
    B=[(1,'1e-9')]
    k=[cert(B,0,propose(B,i)) for i in [7,8,16]]
    d=drop(k[0].centered_value,k[1].centered_value)
    check(wide(d)<F('5.42e-16'))
    agree(d,k[2].value)
    B=[(1-F('1e-12'),20),('1e-12','1e-6')]
    z=Periodic([0],B,0,'.999998',lp=False,posterior_lengths=iter([4,8,12]))
    check(z.lengths==(4,8,12) and z.run()==(2,3))
    print('PASS centered drop factor four and history regression')

if __name__=='__main__':
    constants()
    comparison()
    dense()
    banks()
