'''Check an optimized prefix and geometric continuation without an optimizer.
Heights and speeds are rational proposals, not assumptions of stationarity.'''
from verify84 import *

def joined(n):
    l=F(1,10**6);bank=[(F(1),l)]
    z,v=json.loads(Path('cases84','join'+str(n)+'.json').read_text())
    z=list(map(F,z));v=list(map(F,v))
    check(len(z)==len(v)==n+1 and z[0]==0)
    # Fixed dyadic precision for a common denominator. The true taps
    # are differences of these nodal polygon values.
    dy=lambda x:F(round(x*2**300),2**300)
    e=lambda j:dy(swift(Box(l*j),336).l)
    A=[1/l]+[dy(e(j)*(1/l-l*z[j])) for j in range(1,n+1)]
    r=e(1)
    A.append(r*A[n])
    now=[1+A[1]-A[0]]+[A[j-1]-2*A[j]+A[j+1] for j in range(1,n+1)]
    tail=[(r,[A[n]*(1-r)**2])]
    low=lower([0],0,bank,[(0,u) for u in v+[v[-1]]],352)
    high,_,calls=evaluate([0],0,bank,now,tail,360,52,F(1,10**31))
    check(0<low<=high.r)
    rel=high.r/low-1
    print(n,decimal(low,n=29),decimal(high.r,True,n=29),decimal(rel,True,n=28),calls,flush=True)
    return low,high.r

if __name__=='__main__':
    print('B R_lower H_upper relative_upper panels')
    data=[joined(n) for n in (4,8,12,16,20)]
    L=max(x for x,y in data);U=min(y for x,y in data)
    check(0<L<=U)
    print('name relative_lower relative_upper')
    for name in ('integer3','integer6','integer12','integer24'):
        a,D,b,now,tail,states,_,_=json.loads(Path('cases84',name+'.json').read_text())
        check(read_bank(b)==((F(1),F(1,10**6)),) and parse(D)==0 and phases(a)==(F(0),))
        taps=lambda r:[(parse(x),parse(y)) for x,y in r]
        w=SimpleNamespace(now=taps(now),sections=[(parse(q),taps(h)) for q,h in tail])
        n,t=canonical(a,w)
        cost,_,_=evaluate(a,D,b,n,t,210,26,F(1,10**18))
        check(U<cost.l)
        print(name,decimal(cost.l/U-1,n=14),decimal(cost.r/L-1,True,n=14),flush=True)
    print('PASS five geometric continuations and four historical brackets')
