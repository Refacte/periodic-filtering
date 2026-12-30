"""Periodic Xi_2 and its unique maximum via a 128-sample DFT."""
from phase2 import A,ctx,Q,ball,xi2
if not __debug__:raise RuntimeError('enable assertions')
ctx.prec=384
N=128
ang=2*A.pi()/N
cos=[(ang*i).cos() for i in range(N)]
sin=[(ang*i).sin() for i in range(N)]
v=[xi2((A(2).log()*i/N).exp()) for i in range(N)]
a=[sum(v[i]*cos[i*j%N] for i in range(N))/(N//2) for j in range(N//2)]
b=[sum(v[i]*sin[i*j%N] for i in range(N))/(N//2) for j in range(N//2)]
a[0]/=2
err=ball(Q(1,10**55))
assert 8*10**18*(7*64)**3*10**55 < 22**64
def evald(x,q):
 z=2*A.pi()*x
 acc=a[0] if q==0 else 0
 for j in range(1,N//2):
    t=z*j+q*A.pi()/2
    acc+= j**q*(a[j]*t.cos()+b[j]*t.sin())
 return acc+A(0,err.upper())
if __name__=='__main__':
 for j in range(5):
    print('harmonic',j,a[j],b[j])
 R=(a[1]*a[1]+b[1]*b[1]).sqrt()
 assert ball(Q('2.2107e-9'))<R<ball(Q('2.2108e-9'))
 print('amplitude',R)
 for k in range(3):
    e=sum((abs(a[j])+abs(b[j]))*j**k for j in range(2,N//2))+err
    assert 100*e<R
    print('tail',k,e)
 for left,right,direction in [(Q(1,4),Q(1,2),1),(Q(3,4),Q(1),-1)]:
    assert direction*evald(ball(left),1)>0>direction*evald(ball(right),1)
    for _ in range(108):
        mid=(left+right)/2
        val=direction*evald(ball(mid),1)
        if val>0:left=mid
        else:
            assert val<0
            right=mid
    x=ball(left).union(ball(right))
    value=evald(x,0)
    if direction==1:
        center=Q('.4122784348037659938953')
        lo=Q('.08632388210440019213348380')
    else:
        center=Q('.9122768413178611640099')
        lo=Q('.08632387768291833438425810')
    assert abs(x-ball(center))<ball(Q(1,10**22))
    assert ball(lo)<value<ball(lo+Q(1,10**26))
    print('extremum',x,value)
 print('PASS strict extrema, amplitudes and derivative remainders')
