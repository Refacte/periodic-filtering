'''Untrusted high precision proposal. The verification needs no external packages.'''
import mpmath as mp
from fractions import Fraction as F
import json
from pathlib import Path
mp.mp.dps=56
def propose(a,l,R,m):
    # Escalate after losing a bracket on a long shooting path.
    for extra in (0,64,128):
        with mp.workdps(56+extra):
            try:return _shoot(a,l,R,m,extra)
            except (ArithmeticError,ValueError):pass
    raise ValueError('no reliable shooting bracket. Try a different horizon.')

def _shoot(a,l,R,m,extra):
    M=mp.mpf
    def num(s):
        y=F(s)
        return M(y.numerator)/y.denominator
    u,v,r=map(num,[a,l,R])
    D=[(r/(1+r),u),(1/(1+r),v)]
    E=mp.exp
    K=[[(c*E(-j*w)/w,w,E(-w)) for c,w in D] for j in range(m+1)]
    def f(j,t):
        return sum(p*(1-t+t*b-E(-w*t)) for p,w,b in K[j])
    C=[sum(p*(2-(1+b)*E(w*b/(1+b))) for p,w,b in k) for k in K]
    def shot(t,side):
        q=[M(0),f(0,t)/t]; points=[(0,t)]
        A=1-t*t
        for j in range(1,m):
            h=q[-1]
            # side=+1 means the first height is the upper one.
            A-=side*(-1)**(j+1)*M('1e-13')
            if not 0<A<1:return (1 if A<=0 else -1)*(-1)**j,None
            if h<=0:
                x=0;y=1-mp.sqrt(1-A)
                n=(f(j,y)-(1-y)*h)/y
            else:
                x=1-mp.sqrt(A);y=M(1)
                n=(f(j,x)-(1-x)*h)/x
                if n>0:
                    # The two roots give the secant constraint at t=0.
                    L=M(0);U=mp.sqrt(1-A)
                    for k in range(110+extra*3):
                        b=(L+U)/2;y=1-b;x=1-mp.sqrt(A+b*b)
                        if y*f(j,x)-x*f(j,y)>h*(y-x):L=b
                        else:U=b
                    n=(f(j,y)-(1-y)*h)/y
            q.append(n);points.append((x,y))
            A=1-y*y+x*x
            if abs(n)>100 and j<m-1:return mp.sign(n)*(-1)**j,None
        target=C[m]*(M('1.02') if side*(-1)**(m+1)>0 else M('-.02'))
        return (q[m]-target)*(-1)**(m+1)/C[m],(q,points)
    rows=[]
    for side in [1,-1]:
        L=M(0);U=M(1)
        for _ in range(160+extra*4):
            t=(L+U)/2
            err,z=shot(t,side)
            if z and abs(err)<M('.001'):break
            if err>0:L=t
            else:U=t
        if not z or abs(err)>=M('.001'):raise ValueError('no proposal')
        q,pts=z
        def dec(x):return mp.nstr(x,32)
        rows.append(dict(q=list(map(dec,q)),roots=[[dec(x),dec(y)] for x,y in pts]))
    return dict(fast=str(a),slow=str(l),ratio=str(R),rows=rows)
if __name__=='__main__':
    import sys
    if len(sys.argv)==6:
        _,a,l,g,m,path=sys.argv
        Path(path).write_text(json.dumps(propose(a,l,g,int(m)),indent=2)+'\n')
    else:
        for a,l,g,m in [(12,1,120000,6),(10,'1e-6',1,6),(12,1,10,6)]:
            y=propose(a,l,g,m)
            for row in y['rows']:print([float(t) for t in row['q']])
