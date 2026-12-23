"""Reproduce the window examples. Run python -B replay81.py."""
from window81 import *
import bank80,bank81
from posterior81 import cert
from replay80 import old_phi

def linear(a,bank):
    """Shifted worst error for integrating the piecewise linear interpolant."""
    p=phases(a)
    ans=Box(0)
    for c,l in read_bank(bank):
        E=lambda x:swift(box(l*x),430)
        for x,y in zip(p,p[1:]+(F(1),)):
            h=y-x
            ans+=c*E(x)*(l*h*(1+E(h))/2-(1-E(h)))/(l*l*(1-E(1)))
    return ans

def terminal():
    b=[(F(1,2),F(1,2)),(F(1,2),F(1,2)+F(1,2**160))]
    v,blocks,p,T=bank81.rational_plan(b,2,2,precision=50)
    old=bank80.certified_blocks(b,0,2,2,precision=50)
    new=bank81.certified_blocks(b,0,2,2,precision=50)
    check(p==179 and T==719 and not blocks and new.velocities[-1]==v)
    check(abs(old.velocities[-1]-v)>F('5e-20')+F(2,2**164))
    x,y=[cert(b,0,q.velocities,precision=450,blocks=blocks).tail for q in [old,new]]
    check(x>F('5e-40') and y<F('9e-101'))
    b=[('1/4',r) for r in ['1e-30','1e-20','1e-10','1e-4']]
    q=bank81.certified_blocks(b,0,32,2,precision=150)
    check(q.velocities[-1]==bank81.rational_plan(b,32,2,precision=150)[0])
    check(wide(q.value)<F('6.84e-17'))
    print('PASS terminal preservation, 160-bit separation and four-pole regression',flush=True)
a=[0,'.01','.23','.45','.91']
cases=[([0,'2/3'],0,[(1,1)],12,16,0),(a,0,[(1,'1e-10')],12,16,0),(a,'.001',[('.3','1e-6'),('.7',4)],12,16,0),([0],0,[('1/4',r) for r in ['1e-30','1e-20','1e-10','1e-4']],12,16,0),([0,'.1','.7'],0,[(1,100)],12,8,1),([0,'1/7','3/8','1/2','8/9'],'1/50',[('1/4','1/10'),('1/4',2),('1/2',5)],12,16,0),([0,'1/7','3/8','1/2','8/9'],'1/50',[('1/4','1/10'),('1/4',2),('1/2',5)],36,16,0)]


def run():
    terminal()
    print('case B J shifted_lower filter_upper ratio_minus_one linear_shifted rounding')
    for i,(p,D,b,B,J,g) in enumerate(cases):
        prec=430 if i==3 else 155
        rule,z=synthesize(p,D,b,B,J,prec,graded=g)
        L,H=rule.radius.l,rule.radius.r
        test=linear(p,b)
        check(0<L<=H<test.l and rule.rounding<F('1e-15'))
        check((H-L)/L<F(['.013','.0073','.0104','.118','.0027','.051','.0161'][i]))
        if i==0:
            exact=old_phi(F(1))
            check(L<=exact.l<=exact.r<=H)
        if i in (0,2):
            replay,_=synthesize(p,D,b,B,J,prec,witnesses=z.witnesses())
            check(replay.now==rule.now and replay.sections==rule.sections)
            check(replay.radius.l==L and replay.radius.r==H)
            bad=z.witnesses()
            w=bad[0]
            bad[0]=Proposal(w.z,w.u,tuple([F(1)]+list(w.q[1:])))
            try:design(p,D,b,B,J,prec,witnesses=bad)
            except (ValueError,ArithmeticError):pass
            else:raise ValueError('bad Q accepted')
        mu=sum(c/l for c,l in read_bank(b))
        check(rule.moments()==(1,mu))
        def steady(q,v,k):
            return sum(t*(k+x) for t,x in zip(v,rule.xs))/(1-q)+B*sum(v)*q/(1-q)**2
        y,h=rule.step([2+x for x in rule.xs],[steady(q,v,2+B) for q,v in rule.sections])
        check(y==2+mu and list(h)==[steady(q,v,2) for q,v in rule.sections])
        print(i,B,J,*['%.8g'%float(t) for t in (L,H,H/L-1,test.l,rule.rounding)],flush=True)
    print('PASS seven synthesis cases, steady affine response, two-phase formula, linear baseline and rejection tests')

if __name__=='__main__':run()
