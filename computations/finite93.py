'''Proof checker for individual finite budgets. Standard Python only.
Run python -B -S finite93.py next to proposals93.json.
All inequalities use directed integer bounds. The proposals are untrusted.
See Finite93.tex for the real-variable argument and scaling.'''
import json
from pathlib import Path
from math import factorial
from functools import lru_cache

S=10**108
def need(p,*why):
    if not p:raise ArithmeticError(*why)
class I:
    __slots__=('l','h')
    def __init__(self,l,h=None):
        self.l=l;self.h=l if h is None else h
        need(type(l)==type(self.h)==int and l<=self.h,'interval')
    def __add__(x,y):
        if type(y)==int:y=R(y)
        return I(x.l+y.l,x.h+y.h)
    __radd__=__add__
    def __neg__(x):return I(-x.h,-x.l)
    def __sub__(x,y):return x+(-y)
    def __rsub__(x,y):return -x+y
    def __mul__(x,y):
        if type(y)==int:return I(min(x.l*y,x.h*y),max(x.l*y,x.h*y))
        a,b=x.l,x.h;c,d=y.l,y.h
        p=(a*c,a*d,b*c,b*d)
        return I(min(p)//S,-(-max(p)//S))
    __rmul__=__mul__
    def inv(x):
        need(x.l*x.h>0,'reciprocal')
        return I(S*S//x.h,-(-S*S//x.l))
    def __truediv__(x,y):return x*(R(y) if type(y)==int else y).inv()
    def __rtruediv__(x,y):return x.inv()*y
    def __pow__(x,n):
        need(type(n)==int and n>=0)
        if n==0:return R(1)
        if n==1:return x
        a=x**(n//2)
        return (a*a)*x if n%2 else a*a
    def mid(x):return (x.l+x.h)//2
    def pad(x,w):return I(x.l-w,x.h+w)
    def __repr__(x):return str((x.l,x.h))
def mag(x):return I(max(-x.l,x.h))
def R(a,b=1):return I(a*S//b,-(-a*S//b))
def read(n):return R(n,10**90)
def lo(x):return I(x.l)
def hi(x):return I(x.h)
def pos(x,*msg):need(x.l>0,*msg,x)
def lt(x,y,*msg):pos(y-x,*msg)
def within(x,a,b):lt(a,x);lt(x,b)
need(2**101*S<factorial(101))
@lru_cache(maxsize=50000)
def em(x):
    need(0<=x<=2*S)
    a=S
    for k in range(100,0,-1):a=S-(a*x//(k*S))
    return a
def expneg(x):
    # Taylor truncation <1 unit, accumulated floor errors <= exp(2)<8.
    return I(em(x.h)-10,em(x.l)+10)
def threshold(x):
    h=x/2;s=expneg(h);r=s*s
    return (1-r)*(r+4*s-1)-h*s*(r+3)

class Model:
    def __init__(self,L):
        within(L,R(1147,1000),R(1148,1000))
        self.L=L;self.r=expneg(L);self.c=1/L**2
        within(self.r,R(317,1000),R(318,1000))
        within(self.c,R(75,100),R(77,100))
        self.p=[R(1)]
        for _ in range(200):self.p.append(self.p[-1]*self.r)
        self.A=None
    def setup(self,x,y):
        self.Y=self.r*(y-self.c);self.A=x-self.c;self.B=self.r*(y-self.c)-self.A
    def f(self,t):
        return (1-t)*self.A+self.Y*t+self.c*expneg(self.L*t)
    def slope(self,t):
        return self.B-expneg(self.L*t)/self.L
    def bracket(self,u,v):
        # Convexity and signs certify existence, orientation and uniqueness.
        within(u,R(0),R(1));within(v,R(0),R(1));lt(u,v)
        pos(self.f(lo(u)),'u-');pos(-self.f(hi(u)),'u+')
        pos(-self.f(lo(v)),'v-');pos(self.f(hi(v)),'v+')
    def approx(self,T):
        # Untrusted fixed-point Newton used solely to suggest brackets.
        a,b,c,L=self.A.mid(),self.B.mid(),self.c.mid(),self.L.mid()
        for _ in range(19):
            e=em(L*T//S)
            d=(a+(b*T+c*e)//S)*S//(b-e*S//L)
            T-=d
            if abs(d)<10**7:break
        return I(T)
    def cell(self,x,y):
        self.setup(x,y)
        w=max(10**18,200*(self.L.h-self.L.l+x.h-x.l+y.h-y.l))
        u=self.approx(0).pad(w) if x.l!=0 else R(0)
        v=self.approx(S).pad(w)
        if x.l:self.bracket(u,v)
        else:
            need(x.h==0)
            within(v,R(0),R(1))
            pos(-self.f(lo(v)));pos(self.f(hi(v)))
        def F(t):return t*(self.A+self.B*t/2)+self.c/self.L*(1-expneg(self.L*t))
        cost=F(R(1))-2*(F(v)-F(u))
        left=R(1,2)-(v-u)*(2-v-u)
        right=R(1,2)-(v-u)*(u+v)
        return cost,left,right,u,v
    def curvature(self,x,y,u,v):
        d=S//50000
        self.setup(x.pad(d),y.pad(d))
        u=u.pad(S//2000);v=v.pad(S//2000)
        self.bracket(u,v)
        p=-2/self.slope(u);q=2/self.slope(v)
        pos(p);pos(q)
        # Prove H >= diag(12/5,0) + I/50.
        a=p*(1-u)**2+q*(1-v)**2-R(121,50)
        b=self.r*(p*(1-u)*u+q*(1-v)*v)
        c=self.r**2*(p*u**2+q*v**2)-R(1,50)
        pos(a);pos(a*c-b**2,'curvature')
    def sum(self,Y,box=0):
        cost=R(0);g=[R(0) for _ in Y]
        for j in range(len(Y)-1):
            t,l,h,u,v=self.cell(Y[j],Y[j+1])
            if 1<=j<=box:self.curvature(Y[j],Y[j+1],u,v)
            cost+=self.p[j]*t
            g[j]+=l;g[j+1]+=h
        # g_i is the derivative divided by r^i
        return cost,g
    def base(self,Y,N):
        need(len(Y)==185 and Y[0].l==Y[0].h==0)
        for y in Y[1:]:within(y,R(1,20),R(3,20))
        val,g=self.sum(Y+[Y[-1],Y[-1]],N+1)
        err=I(max(mag(v).h for v in g[1:-1]))
        return lo(val-20*err)
    def trial(self,raw,N,k,free):
        B=N-k;M=160
        h=[R(0)]+list(map(read,raw[:N-1]))
        need(len(raw)==N-1+int(free))
        v=read(raw[-1]) if free else R(1)
        within(v,R(999,1000),R(1001,1000))
        for j in range(N,M+k):
            h.append(self.c+(h[j-k]-self.c)*v)
        for a in h[1:]:within(a,R(1,20),R(3,20))
        # Strict physical tap positivity up to the last independent tap.
        r,c=self.r,self.c
        pos(c*(self.L-1+r)-r*h[1])
        for j in range(1,N+1):
            pos((r+1/r-2)*c+2*h[j]-h[j-1]/r-r*h[j+1])
        val,g=self.sum(h[:M+1])
        upper=hi(val+10*self.p[M])
        return (upper,val,h,g,v,k,free)
    def localize(self,N,Y,base,U):
        r,c,p=self.r,self.c,self.p
        lt(U,R(1))
        d=U-base
        pos(d)
        lt(d,p[N+1]*R(1,100)*R(1,50000)**2,'leave box')
        # sum r^j (X_j-Y_j)^2 <= D
        D=hi(5*d/6)
        lt(D,p[N+1]*R(1,2000000)**2,'small sites')
        # Determinant in the four distinct coordinates for all k >= 3.
        Z=[y-c for y in Y]
        for B in range(N-2):
            defect=Z[N]*Z[B+1]-Z[N+1]*Z[B]
            budget=R(0)
            for i,j in [(N,B+1),(B+1,N),(N+1,B),(B,N+1)]:
                if i:budget+=(mag(Z[j])+R(1,2000000))**2/p[i]
            lt(D*budget,defect**2,'unexcluded B',B)
        for B in (N-1,N-2):
            # Forces near-unity v for either competing stride.
            rad=S//2000000
            v=(Y[N].pad(rad)-c)/(Y[B].pad(rad)-c)
            lt(mag(v-1),R(1,10000))
        # The first few physical sites and 100-cell near-rate test.
        for j in range(N):
            self.setup(Y[j],Y[j+1])
            lt(self.f(R(1,2)),R(-3,1000))
        for y in Y[1:N+1]:
            within(y,R(6,100),R(12,100))
        for y in Y[N-2:N+1]:
            within(y,R(86,1000),R(87,1000))
    def lower(self,N,Y,T):
        U,val,h,g,v,k,free=T
        p=self.p;B=N-k;V=R(1001,1000)
        for i in range(1,N+2):
            lt(mag(h[i]-Y[i]),R(1,50000))
        # Stationarity residual projected onto the independent coordinates.
        a=[g[i]*p[i] for i in range(N)]
        dv=R(0);loss=R(0)
        for i in range(N,len(g)):
            n,l=divmod(i-B,k);j=B+l
            t=p[i]*g[i]
            a[j]+=t*v**n
            if free:
                dv+=t*n*(h[j]-self.c)*v**(n-1)
                # |Delta v| <= 4 sqrt(S / p_N), |h_j-c| <= 1
                err=4*n*V**(n-1)
                if n>=2:err+=8*n*(n-1)*V**(n-2)
                loss+=mag(t)*err
        lt(loss,p[N]/5,'nonconvex remainder')
        d2=sum(mag(a[i])**2/p[i] for i in range(1,N))
        corr=(d2+16*mag(dv)**2/p[N])/2
        return lo(val-corr)

def labels(N):
    return [('p1',1,False),('p2',2,False),('f1',1,True),('f2',2,True)]
def at(row,L,global_test=True):
    N=row['N'];m=Model(L)
    Y=[R(0)]+list(map(read,row['ref']))
    ts={label:m.trial(row[label],N,k,fr) for label,k,fr in labels(N)}
    if global_test:
        U=I(max(t[0].h for t in ts.values()))
        m.localize(N,Y,m.base(Y,N),U)
    return {key:I(m.lower(N,Y,t).l,t[0].h) for key,t in ts.items()}

def gap(v,p):return v[p+'2']-v[p+'1']
def winner(g):
    need(g.h<0 or g.l>0,'comparison')
    return 1 if g.l>0 else 2
def main():
    rows=json.loads(Path(__file__).with_name('proposals93.json').read_text(encoding='utf8'))
    need([(v['N'],v['kind']) for v in rows]==[(n,k) for n in (24,25)
                                           for k in ('tie','split','prescribed','free')])
    w=R(1,10**35)
    for d in rows:
        n=d['N'];k=d['kind'];l=read(d['lambda'])
        center=d['lambda']//10**54
        if k!='tie':l=R(center,10**36)
        if k in ('tie','split'):
            # Whole rational interval, or enclosing the exact root.
            rad=S//(10**85 if k=='tie' else 10**78)
            L=l.pad(rad)
            if k=='tie':
                pos(threshold(lo(L)));pos(-threshold(hi(L)))
            a=at(d,L)
            p,f=winner(gap(a,'p')),winner(gap(a,'f'))
            need(p==1+n%2 and f==(p if k=='tie' else 3-p))
            print('PASS',n,k,'strides',p,f,'center x 10^36' if k!='tie' else 'root near x 10^36',center)
        else:
            # One localization covering all four points and their convex hull.
            at(d,l.pad(2*w.h))
            A,B,C,D=[at(d,l+w*i,False) for i in (-2,-1,1,2)]
            m=k[0]
            pos(gap(B,m));pos(-gap(C,m))
            # Secant inequality with semiconcavity and Lipschitz slack.
            sec=(B[m+'2']-A[m+'2']-D[m+'1']+C[m+'1'])/w
            lt(sec+3*10**5*w+R(8,10**40),-R(1,10**28),'secant')
            print('PASS',n,k,'unique in center +/- 10^-35, center x 10^36',center)
    print('PASS all strides and both conventions at the central and split tests')
if __name__=='__main__':main()
