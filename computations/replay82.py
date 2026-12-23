'''Check the two obstructions and the overlapping filter.'''
from overlap82 import *
def barriers():
    b=F(3,4)
    def J(u,v):
        w=(b+u-v)/2
        m=b/2-b*(u+v)/(4*w)
        l,r=m-w/2,m+w/2
        check(0<l<r<b and b*u+b*b/2-(b-l)**2+(b-r)**2==0 and u+b-2*w==v)
        return u*b*b/2+b**3/6-((b-l)**3-(b-r)**3)/3
    e,t,d,u=F(1,32),F(1,16),F(3,16),F(1,8)
    M=J(u,-u)-(t+d)**3/12
    diff=e*(d*d-t*t)/2+J(u-e,-u)+J(u,-u-e)-2*J(u,-u)
    check(M==F(3,128) and diff==F(1619,5586944) and diff/M==F(1619,130944))
    for h in (4,20,100,500):
        l=F(1,2**h);z=l*l;q=(1-z)**2/8-F(1,32)
        check(q>=F(1,32) and l*(q/z-z/2)>1/(40*l))
    print('PASS separate penalty and raw cycle obstructions',flush=True)
def run():
    barriers()
    print('case k J shifted_lower rational_upper relative_gap k2_gap rounding',flush=True)
    for name,a,d,bank,ks in [
        ('integer',[0],0,[(1,'1e-6')],(3,6,12,24,48)),
        ('split',[0,'3/16','15/16'],'1/8',[(1,'1e-6')],(3,6,12,24)),
        ('two',[0,'1/65536'],1,[('2/3','1e-6'),('1/3','1/256')],(4,))]:
        for k in ks:
            J=32
            rule,ws=design(a,d,bank,k=k,J=J,depth=7,precision=165)
            if k in [3,4]:
                again,_=design(a,d,bank,k=k,J=J,depth=7,precision=165,witnesses=ws)
                check(again.now==rule.now and again.sections==rule.sections)
                check(again.radius.l==rule.radius.l and again.radius.r==rule.radius.r)
            mu=sum(c/l for c,l in read_bank(bank))
            check(rule.moments()==(1,mu))
            def steady(q,v,j):
                return sum(t*((x+j)/(1-q)+q/(1-q)**2) for x,t in v)
            y,z=rule.step(lambda x:2+x,[steady(q,v,3) for q,v in rule.sections])
            check(y==2+mu and list(z)==[steady(q,v,2) for q,v in rule.sections])
            low,hi=rule.radius.l,rule.radius.r
            check(0<low<=hi and rule.rounding<F('1e-22'))
            gap=hi/low-1
            print(name,k,J,'%.11g %.11g %.9g %.9g %.5g'%(low,hi,gap,k*k*gap,rule.rounding),flush=True)
    print('PASS rational moments, recursive affine state, dual and periodic checks',flush=True)
if __name__=='__main__':run()
