'''A second feasible rule bounds R from above. Use only rational taps.
Both the saved filter and this simpler competitor are evaluated afresh.'''
from verify84 import *

def competitor(a,bank):
    a=phases(a);m=len(a)
    now=[F(0)]*(2 if m!=3 else m)
    tail=[]
    # Use integer times alone, except for the split grid where only the
    # origin and the two nonintegral phases are charged.
    for c,l in read_bank(bank):
        r=swift(Box(l),224).l
        check(0<r<1)
        if m!=3:
            A=r*(1/l-l*F(3,32))
            now[0]+=c*(1+A-1/l)
            now[1]+=c*(1/l-(2-r)*A)
            tail.append((r,[c*A*(1-r)**2]))
        else:
            x,y=a[1:];check((x,y)==(F(3,16),F(15,16)))
            val=lambda t:swift(Box(l*t),224).l*(1/l-l*F(5,128))
            X,Y=val(x),val(y)
            s=(X-1/l)/x;u=(Y-X)/(y-x);v=(r*X-Y)/(1+x-y)
            now[0]+=c*(1+s)
            now[1]+=c*(u-s)
            now[2]+=c*(v-u)
            tail.append((r,[0,c*(r*u-v),c*r*(v-u)]))
    return (a if m==3 else [0]),now,tail

def compare(name):
    a,D,b,now,tail,states,_,_=json.loads(Path('cases84',name+'.json').read_text())
    taps=lambda r:[(parse(x),parse(y)) for x,y in r]
    w=SimpleNamespace(now=taps(now),sections=[(parse(q),taps(h)) for q,h in tail])
    n,t=canonical(a,w)
    lo=lower(a,D,b,states,198)
    z,nt,tt=competitor(a,b)
    comp,_,_=evaluate(z,D,b,nt,tt,190,24,F(1,10**16))
    y,_,_=evaluate(a,D,b,n,t,190,19,F(1,10**14))
    check(lo>0 and lo<=comp.r<y.l)
    print(name,decimal(comp.r,True),decimal(y.l/comp.r-1),decimal(y.r/lo-1,True),flush=True)

if __name__=='__main__':
    print('name R_upper relative_lower relative_upper')
    for f in ('integer3','integer6','integer12','integer24','split','bank'):compare(f)
    print('PASS six strictly positive two-sided excess bounds')
