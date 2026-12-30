"""Guaranteed central cuts for a finite zero-terminal record.
Exact rational matrix arithmetic. Interval scalar oracle. A reference algorithm,
not intended to allocate the full worst-case dense record on a laptop.
"""
from math import isqrt,ceil,lcm
from flint import fmpz
from fractions import Fraction as Q
from locate import rational,terms,parse,constants,check,ball as scalar,arb,ctx
def ball(a):
    if isinstance(a,Q):return arb(a.numerator)/a.denominator
    return scalar(a)
def exact(a):
    t=a.fmpq()
    return Q(int(t.numerator),int(t.denominator))
def dot(x,y):return sum(a*b for a,b in zip(x,y))

def minimize(d,R,L,eps,oracle):
    """oracle(x) gives a rational upper bound within eps/8 and a rational
    slope within eps/(64*d*R) per coordinate of an affine minorant
    touching within eps/8 at x.
    R>=1 bounds twice the Euclidean norm of some minimizer. L>=1 bounds
    the sup-norm Lipschitz constant. d>=2 and 0<eps<=1.
    """
    check(d>=2 and R>=1 and L>=1 and 0<eps<=1,'cut parameters')
    R,L,eps=map(Q,(R,L,eps))
    ratio=8*R*L/eps
    limit=4*d*d*(ratio.numerator.bit_length()-ratio.denominator.bit_length()+1)
    c=[Q(0)]*d
    D=R.denominator**2
    H=[[fmpz(R.numerator**2 if i==j else 0) for j in range(d)] for i in range(d)]
    best=None;calls=0
    for t in range(limit):
        if max(map(abs,c))>2*R:
            j=max(range(d),key=lambda i:abs(c[i]))
            g=[Q(0)]*d;g[j]=Q(1 if c[j]>0 else -1)
        else:
            val,g=oracle(c)
            calls+=1
            if best is None or val<best[0]:best=(val,c[:])
            if not any(g):break
        # Use integer representatives for H/D and a positive rescaling of g.
        l=lcm(*(v.denominator for v in g))
        G=[fmpz(v.numerator*(l//v.denominator)) for v in g]
        w=[dot(row,G) for row in H];s=dot(G,w)
        check(s>0,'metric')
        # The normalized cut direction is w/sqrt(s*D).
        rad=int(s*D)
        bits=(rad.bit_length()+1)//2+(8*d).bit_length()
        u=isqrt((1<<(2*bits))//rad)
        check(u>=8*d,'reciprocal precision')
        c=[x-Q(u*int(a),(d+1)<<bits) for x,a in zip(c,w)]
        factor=(1+Q(1,8*d*d))**2*Q(d*d,d*d-1)
        den=(16*d**3)<<(2*((2*t+2+d-1)//d))
        num=factor.numerator*den
        scale=(d+1)*s
        divisor=factor.denominator*D*scale
        for i in range(d):
            for j in range(i+1):
                a=(H[i][j]*scale-2*w[i]*w[j])*num
                H[i][j]=H[j][i]=a//divisor+(d if i==j else 0)
        D=den
    return dict(upper=best[0],x=best[1],iterations=t+1,queries=calls,limit=limit)

def integral(row,x,y,eta):
    """Enclose absolute integral and both signed moments on one cell.
    Convex chord, exterior tangents, or a full charge on uncertain panels.
    """
    def node(v):
        f=x*(1-v)+y*v;g=y-x
        z=x*v+(y-x)*v*v/2
        for t,c,q in row:
            e=(-t*v).expm1()
            f+=c*(e-v*q)
            g-=c*(t*(1+e)+q)
            z+=c*(-e/t-v-q*v*v/2)
        return (v,f,g,z)
    stack=[(node(arb(0)),node(arb(1)))]
    V=A=B=arb(0)
    limit=12*ctx.prec
    while stack:
        limit-=1
        if limit<0:raise ArithmeticError('panel precision')
        left,right=stack.pop()
        a,f,g,z=left;b,h,l,w=right
        width=b-a
        if f<=0 and h<=0:sgn=-1
        elif (f>=0 and g>=0) or (h>=0 and l<=0):sgn=1
        elif width<eta:
            cap=abs(f)+width*(abs(g)+abs(l))
            V+=arb(0,(width*cap).upper())
            A+=arb(0,width.upper());B+=arb(0,width.upper())
            continue
        else:
            m=node((a+b)/2)
            stack.extend([(left,m),(m,right)])
            continue
        V+=sgn*(w-z)
        B+=sgn*width*(b+a)/2
        A+=sgn*width*(1-(b+a)/2)
    return V,A,B

def finite(poles,b,n,kept,eps):
    """Cells b,...,b+n-1. Kept indices relative to b. b=0 fixed, else
    b odd with incoming 2q_(b-1)<=1/2. Absolute objective tolerance eps.
    Heights in the original bank units. No automatic memory allocation cap.
    """
    old=ctx.prec
    try:
        eps=rational(eps);kept=list(kept);poles=list(poles)
        check(type(b) is int and (b==0 or (b>0 and b%2)) and n>=3 and 0<eps<=1,'record')
        check(len(set(kept))==len(kept) and all(0<j<n and (b+j)%2==0 for j in kept),'constraints')
        d=n-int(b==0)
        L=n+1+2*len(kept)
        data=parse(poles)
        def setup():
            rows=terms(data)
            v=[(t,a*(-t*b).exp(),c*(-t*b).exp()) for t,a,c in rows]
            K,m,M,p=constants(v,n)
            th=2*m[0]/sum(c*t.exp() for t,a,c in v) if b else ball('.5')
            check(th>0 and th<ball('.6'),'need precision or smaller incoming term')
            return K,M,th,m,p
        ctx.prec=112
        while True:
            try:
                K,M,theta,m,p=setup()
                break
            except ValueError as exc:
                if str(exc) not in ('increase precision for the cell moment','need precision or smaller incoming term'):raise
                # Avoid an undecidable equality on disallowed inputs.
                rows=None
                try:rows=terms(data)
                except ValueError:pass
                if b and rows:
                    a=sum(c*(-t*b).exp() for t,_,c in rows)
                    z=sum(c*(-t*(b-1)).exp() for t,_,c in rows)
                    if 2*a>ball('.55')*z:raise
                ctx.prec*=2
        R=max(1,ceil(exact((8*d*sum(m[:-1])/theta).upper())))
        def oracle(c):
            nonlocal K,M,theta,m,p
            while True:
                try:
                    x=([arb(0)] if b==0 else [])+[ball(y) for y in c]+[arb(0)]
                    V=(theta-ball('.5'))*x[0]
                    G=[theta-ball('.5')]+[arb(0)]*n
                    eta=ball(eps)/(4096*n*d*R*(1+8*R+p[0]))
                    for j in range(n):
                        z,u,v=integral(K[j],x[j],x[j+1],eta)
                        V+=z;G[j]+=u;G[j+1]+=v
                    for j in kept:
                        # A hinge choice near equality is allowed via an
                        # epsilon-supporting plane, checked below.
                        sl=M[j]+2*x[j]-x[j-1]-x[j+1]
                        if sl.mid()<0:
                            V-=sl/2;G[j]-=1;G[j-1]+=ball('.5');G[j+1]+=ball('.5')
                        if not (sl>=0 or sl<=0):V+=arb(0,abs(sl).upper())
                    g=G[int(b==0):n]
                    if V.rad()<ball(eps)/32 and all(y.rad()<ball(eps)/(64*d*R) for y in g):
                        return exact(V.upper()),[exact(y.mid()) for y in g]
                except ArithmeticError:pass
                ctx.prec*=2
                K,M,theta,m,p=setup()
        return minimize(d,R,L,eps,oracle)
    finally:ctx.prec=old
