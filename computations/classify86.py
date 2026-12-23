'''Certify signs for the infinite noiseless filter. Standard-library replay.
Input arrays are untrusted. All signs required by the proof are checked strictly.
'''
from fractions import Fraction as F
from compressed85 import swift,box,Box,check,total
from functools import lru_cache
from pathlib import Path
from decimal import Decimal,localcontext,ROUND_CEILING,ROUND_FLOOR
import json,sys

@lru_cache(None)
def E(x):return Box(1) if not x else swift(box(x),240)

def fmt(q,up):
    with localcontext() as c:
        c.prec=8;c.rounding=ROUND_CEILING if up else ROUND_FLOOR
        return str(Decimal(q.numerator)/Decimal(q.denominator))

def verify(data):
    a,l,g=[F(data[k]) for k in ('fast','slow','ratio')]
    check(a>l>0 and g>0)
    D=[(g/(1+g),a),(1/(1+g),l)]
    R=E(l);d=R/(1+R)

    # For exp(+lambda*delta), invert a positive enclosure of exp(-lambda*delta).
    def ceiling(j):return total(c*E(j*b)*(2-(1+E(b))/swift(b*E(b)/(1+E(b)),240))/b for c,b in D)
    def val(j,x,q,r):
        return (1-x)*q+x*r+total(c*(E(b*(j+x))-(1-x)*E(b*j)-x*E(b*(j+1)))/b for c,b in D)
    def mass(j):return total(c*(E((j-1)*b)+E((j+1)*b)-2*E(j*b))/b for c,b in D)
    # Tail from m, with interior faces at and beyond m.
    m=len(data['rows'][0]['q'])-1
    check(m>=3 and len(data['rows'])==2)
    check((g*a*E((m-1)*(a-l))).r < (l*R*d/4).l)
    cm=ceiling(m);cp=ceiling(m-1)
    check(cm.l>0 and cp.l>0)
    eps=F(1,10**18)
    Q=[]
    for side,row in zip((1,-1),data['rows']):
        z=list(map(F,row['q']))
        check(len(z)==m+1 and z[0]==0 and 0<z[m-1]<cp.l)
        check(z[m]>cm.r if side*(-1)**(m+1)>0 else z[m]<0)
        check(len(row['roots'])==m)
        Q.append(z)
        B=[]
        for j,pair in enumerate(row['roots']):
            x,y=map(F,pair)
            q,r=z[j:j+2]
            check(0<=x<y<=1 and y-x>2*eps)
            def test(t,sign):
                V=val(j,t,q,r)
                check(0<=t<=1 and (V.l>0 if sign>0 else V.r<0))
            if x==0:check(q<=0)
            else:test(x-eps,1)
            if y==1:check(r<=0)
            else:test(y+eps,1)
            test(x+eps,-1);test(y-eps,-1)
            # Outer left and right negative hat weights, then inner ones.
            def hats(u,v):return ((v-u)*(2-u-v)/2,(v-u)*(u+v)/2)
            B.append([hats(max(0,x-eps),min(1,y+eps)),hats(x+eps,y-eps)])
        for j in range(1,m):
            s=side*(-1)**(j+1)
            i=0 if s==1 else 1
            check(s*(1-2*(B[j-1][i][1]+B[j][i][0]))>0)
    lo=[min(x) for x in zip(*Q)];hi=[max(x) for x in zip(*Q)]
    check(all((Q[0][j]-Q[1][j])*(-1)**(j+1)>0 for j in range(1,m+1)))
    check(lo[1]>0)
    out=[]
    for j in range(1,m):
        if lo[j]>=0:continue
        h=mass(j)
        lb=h.l+2*lo[j]-hi[j-1]-hi[j+1]
        ub=h.r+2*hi[j]-lo[j-1]-lo[j+1]
        check(lb>0 or ub<0)
        out.append((j,hi[j]<0,fmt(lb,False),fmt(ub,True),'negative' if ub<0 else 'positive'))
    return (str(a),str(l),str(g),m,out)
if __name__=='__main__':
    paths=sys.argv[1:] or sorted(Path('signs86').glob('*.json'))
    check(len(paths)>0)
    for p in paths:print(verify(json.loads(Path(p).read_text(),parse_float=str)))
    print('PASS strict infinite sign certificates',len(paths))
