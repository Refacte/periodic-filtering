'''Certified evaluation of the actual full-history linear rule.
Input is an explicit rational prefix plus phase vectors times q**age.
All computations of the bounds use only integers and fractions.'''
from fractions import Fraction as F
from functools import lru_cache
from runs84 import model, integral, plus, signature, absum, Box, box, check, bits
from inverse76 import swift
from dense80 import phases,read_bank,parse,profile

def mag(x):
    v=box(x);return max(abs(v.l),abs(v.r))

def sumBox(x):
    return sum(x,Box(0))

def rd(B,p):
    B=box(B);t=1<<p
    return Box(F(B.l*t//1,t),-F((-B.r*t)//1,t))

def checked(a,bank,now,tail):
    a=tuple(map(parse,a));check(a==phases(a));m=len(a)
    bank=read_bank(bank)
    now=tuple(map(parse,now))
    tail=tuple((parse(q),tuple(map(parse,b))) for q,b in tail)
    check(len(now)%m==0)
    M=len(now)//m
    check(all(len(b)==m and 0<=q<1 for q,b in tail))
    mass=sum(now,F());first=sum((v*(i//m+a[i%m]) for i,v in enumerate(now)),F())
    for q,b in tail:
        mass+=sum(b)/(1-q)
        first+=sum(v*(M+y+q/(1-q))/(1-q) for v,y in zip(b,a))
    check(mass==1 and first==sum(c/l for c,l in bank))
    return a,bank,now,tail

def canonical(a,stream):
    '''Convert the previous overlapping design Stream without any rounding.'''
    a=tuple(map(parse,a));check(a==phases(a));m=len(a)
    xs=[x for x,v in stream.now]+[x for q,g in stream.sections for x,v in g]
    M=1+int(max(xs))
    now=[F(0)]*(m*M);tail=[]
    def loc(x):
        j=int(x);check(j>=0)
        return j,a.index(x-j)
    for x,b in stream.now:
        j,i=loc(x);now[j*m+i]+=b
    for q,g in stream.sections:
        d=[F(0)]*(m*(M+1))
        for x,b in g:
            j,i=loc(x);d[j*m+i]+=b
        for j in range(m*M):
            now[j]+=d[j];d[j+m]+=q*d[j]
        tail.append((q,tuple(d[m*M:])))
    return tuple(now),tuple(tail)

def mixture(v,p):
    '''Group nearby bases with a fully charged l1 error, then use sign runs.'''
    terms,E=model(v)
    z=[]
    for a,q in terms:
        if z:
            b,r=z[-1]
            delta=abs(a)*(q-r)/((1-q)*(1-r))
            if delta<=F(1,1<<(p//3)):
                z[-1]=(a+b,r);E+=delta
                continue
        z.append((a,q))
    return [(a,q) for a,q in z if a],E

def panel(B,X,Y,L,R,h,p):
    '''B signed integral; X,Y endpoint values; L,R tangent endpoints.
    Each input is a list of (amplitude,base) boxes over the age index.'''
    z,e=mixture(B,p)
    runs=signature(z,p)
    val=F();error=F()
    for l,r,s in runs:
        val+=(s*integral(z,l,r,p)).l
        for v in ((X,Y) if s==-1 else (L,R)):
            c,d=mixture([(-s*a,b) for a,b in v],p)
            error+=plus(c,l,r,p).r+d
    lo=max(F(),val-e)
    top=sum((s*integral(z,l,r,p)).r for l,r,s in runs)+e+h*error
    check(top>=lo)
    return Box(lo,top)

def gap(h,phys,aff,p,depth,eps):
    '''phys terms are (c exp(-lambda*x)/lambda,lambda,age factor).
    aff terms are (value,slope,age factor) at the gap's left endpoint.'''
    calls=0
    @lru_cache(None)
    def f(y,l):return Box(1) if y==0 else swift(box(l*y),p)
    @lru_cache(None)
    def val(y):
        return [(v*f(y,l),r) for v,l,r in phys]+[(box(b)+d*y,r) for b,d,r in aff]
    def visit(a,b,dep):
        nonlocal calls
        calls+=1
        w=b-a;m=(a+b)/2
        B=[(v*(f(a,l)-f(b,l))/l,r) for v,l,r in phys]+[((box(c)+d*m)*w,r) for c,d,r in aff]
        A=[(v*f(m,l),l,r) for v,l,r in phys]
        def tangent(y):
            return [(v*(1-l*(y-m)),r) for v,l,r in A]+[(box(c)+d*y,r) for c,d,r in aff]
        amt=panel(B,val(a),val(b),tangent(a),tangent(b),w,p)
        if dep<=0 or amt.r-amt.l<=eps:return amt
        return visit(a,m,dep-1)+visit(m,b,dep-1)
    return rd(visit(F(),h,depth),p),calls

def evaluate(a,D,bank,now,tail,p=148,depth=14,eps=F(1,10**14)):
    '''Return a box for H, terminal tap charge box and number of tried panels.
    A depth or width cap can give a wide box. Acceptance always uses its width.'''
    a,bank,now,tail=checked(a,bank,now,tail)
    check(p>=24 and depth>=0 and eps>=0)
    D=parse(D);check(D>=0)
    m=len(a);M=len(now)//m
    @lru_cache(None)
    def exp(x):return Box(1) if x==0 else swift(box(x),p)
    check(all(exp(l).r<1 for c,l in bank))
    penalty=Box(sum(max(-v,0) for v in now)*D)
    def X(j):return j//m+a[j%m]
    def physical(x,rep):
        return [(c*exp(l*x)/l,l,exp(l) if rep else F(0)) for c,l in bank]
    Y=F();Z=F()
    for q,b in tail:
        Z+=sum(b)/(1-q)
        Y+=sum(t*(x+q/(1-q))/(1-q) for t,x in zip(b,a))
    H=Box(0);n=0
    for j in reversed(range(len(now))):
        x=X(j);h=X(j+1)-x
        Y+=h*Z
        cost,calls=gap(h,physical(x,False),[(-Y,Z,F(0))],p,depth,eps)
        H+=cost;n+=calls
        Z+=now[j]
    check(Z==1 and Y==sum(c/l for c,l in bank))
    last=Box(0)
    for i,x in enumerate(a):
        aff=[];modes=[]
        for q,b in tail:
            W=V=F(0)
            for j,y in enumerate(a):
                t=int(j<=i)
                w=b[j]*q**t/(1-q)
                V+=w*(y-x+t+q/(1-q));W+=w
            aff.append((-V,W,q));modes.append((-b[i],q))
        charge=plus(modes,p=p)*D
        last+=charge
        cost,calls=gap(X(i+1)-x,physical(M+x,True),aff,p,depth,eps)
        H+=cost;n+=calls
    return rd(H+penalty+last,p),last,n

def lower(a,D,bank,states,p=160):
    '''One feasible trajectory. Last period repeats, with identical end traces.'''
    a=tuple(map(parse,a));check(a==phases(a));D=parse(D);bank=read_bank(bank);m=len(a)
    states=tuple((parse(z),parse(v)) for z,v in states)
    check(len(states)>m and (len(states)-1)%m==0 and states[-1]==states[-1-m])
    check(all(-D<=z<=0 for z,u in states))
    @lru_cache(None)
    def E(t):return Box(1) if t==0 else swift(box(t),p)
    total=Box(0)
    for i,((z,u),(y,v)) in enumerate(zip(states,states[1:])):
        x=i//m+a[i%m];h=(i+1)//m+a[(i+1)%m]-x
        l,r=profile(h,z,u,y,v)
        for c,b in bank:
            # Twice integrate by parts on the normalized arc.
            w=z+u/b-E(b*h)*(y+v/b)+(1-E(b*h)-2*(E(b*l)-E(b*r)))/(b*b)
            if i>=len(states)-1-m:w/=1-E(b)
            total+=rd(c*E(b*x)*w,p)
    return max(F(0),total.l)
