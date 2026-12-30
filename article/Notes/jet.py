"""First derivative of the renormalized phase. Standard library, exact rationals.
Use coefficient(t) with Fraction inputs. Run with assertions for the certificate.
"""
from math import isqrt, ceil
from phasefast import profile, _coeff, _logfloor, _normalize, solve
from inverse import _exp, inverse
from fractions import Fraction as Q
from math import comb, factorial
def polis(m):
    p=[Q(0)]
    for n in range(2,m+2):
        f=Q((-1)**n*(n-1),n*2**n)
        p.append(2*(f-sum(p[i]*Q(comb(i,n-i),2**(n-i)) for i in range((n+1)//2,n-1)))/(n-1))
    q=[Q(0)]
    for n in range(m):
        # [x^n] E1(x) = A0/12 - L0/24 - 2/3 (2+x)^-3 + (2+x)^-2/2
        c=Q((-1)**n,2**n)*(Q(1,12)+(Q(1,12*n) if n else 0)-Q(comb(n+2,2),12)+Q(n+1,8))
        c-=sum(i*p[i]*Q(comb(i-1,n-i+1),2**(n-i+2)) for i in range((n+1)//2+1,n+2))
        if n<2:assert c==0
        else:q.append(2*(c-sum(q[i]*Q(comb(i,n-i),2**(n-i)) for i in range((n+1)//2,n-1)))/(n-1))
    return p,q

def log_interval(y,P):
    # Logarithm base e of a rational (the name refers to normalization).
    z,n=_normalize(y)
    h=1<<P
    u=Q(_logfloor(z,P)-n*_logfloor(Q(2),P),h)
    e=Q((1+abs(n))*(P+1),h)
    return u-e,u+e

def height(t,N,P):
    H=1<<P
    l=u=-H
    L=U=0
    for _ in range(N):
        L,U=H//2+(H+l)*L//H,H//2-(-(H+u)*U//H)
        l,u=l+l*l//(2*H),u-(-u*u//(2*H))
    assert -H<l<=u<0 and 0<L<=U
    k=(P-1).bit_length()
    top=2*_exp(t*(1<<k),P)
    y=int(H*top/(1+Q(8,H)))-2*H
    z=ceil(H*top)
    A,B=-H,0
    for _ in range(k+2+N):
        assert H<y<=z
        y,z=isqrt(H*(2*y-H)),1+isqrt(H*(2*z-H)-1)
        A,B=(A-H//2)*H//y,-((H//2-B)*H//z)
    assert H<y<=z and A<=B<0
    return tuple(Q(x,H) for x in (l,u,L,U,y-H,z-H,A,B))

def horner(p,x):
    a=0
    for c in reversed(p):a=a*x+c
    return a

def coefficient(t,m=28,P=192):
    if not __debug__:raise RuntimeError('enable assertions')
    assert isinstance(t,(int,Q)) and 1<=t<=2 and m>=4 and P>=32
    p,q=polis(m)
    d=Q(1,m)
    y=d+d*d/2
    dp=[i*p[i] for i in range(1,m+1)]
    L=2+horner(list(map(abs,dp)),y)/2+horner(list(map(abs,q)),d)+horner(list(map(abs,q)),y)
    N=32*m
    err=Q(12*m*m,N*8**(m-2))*(L+12*m*m*(m+2))
    a,c,A,C,b,e,B,E=height(Q(t),N,P)
    def term(x,h):
        return (-2/(3*x**3)-1/(2*x**2)+1/(6*x)+horner(q,x)
                +(-2/x**2-1/x+horner(dp,x))*h)
    # Mean-value bounds for the rational part in the displayed rectangles.
    for x,u,h,H in [(a,c,A,C),(b,e,B,E)]:
        assert x*u>0 and 1/(2*Q(N))<=min(abs(x),abs(u))<=max(abs(x),abs(u))<=Q(5,N)
        assert max(abs(h),abs(H))<=N
        r=Q(5,N)
        dx=2*(2*N)**4+(2*N)**3+4*N*N+sum(i*abs(v)*r**(i-1) for i,v in enumerate(q) if i)
        dx+=N*(4*(2*N)**3+(2*N)**2+sum(i*abs(v)*r**(i-1) for i,v in enumerate(dp) if i))
        dh=8*N*N+2*N+horner(list(map(abs,dp)),r)
        err+=dx*(u-x)+dh*(H-h)
    l=log_interval(b/(-a),P)[0]
    u=log_interval(e/(-c),P)[1]
    approx=term(b,B)-term(a,A)
    h=1<<P
    return Q((approx+l/12-err)*h//1,h),Q(ceil((approx+u/12+err)*h),h)

def sub(a,b):return a[0]-b[1],a[1]-b[0]
def mul(a,b):
    v=[x*y for x in a for y in b]
    return min(v),max(v)
def inside(a,l,u):assert Q(l)<a[0]<=a[1]<Q(u),a
def meet(a,b):assert max(a[0],b[0])<=min(a[1],b[1])
from fractions import Fraction as Q
def add(*args):
    z={}
    for p in args:
        for k,v in p.items():z[k]=z.get(k,0)+v
    return {k:v for k,v in z.items() if v}
def prod(*args):
    z={(0,0):Q(1)}
    for a in args:
        if not isinstance(a,dict):a={(0,0):a}
        z=add(*[{(i+k,j+l):v*u for (i,j),v in z.items()} for (k,l),u in a.items()])
    return z
def diff(z,d):
    return {(i+d-1,j-d):v*(i,j)[d] for (i,j),v in z.items() if (i,j)[d]}
def weights():
    x={(1,0):1}
    a={(0,0):2,(1,0):1}
    v={(0,1):1}
    D=add(prod(a,a),v)
    C={(0,0):1,(0,1):Q(1,12),(0,2):-Q(19,720)}
    B={(0,0):Q(1,2),(0,1):-Q(1,24),(0,2):Q(3,160)}
    p={(1,0):Q(1,4),(2,0):-Q(1,12),(3,0):Q(13,288),(4,0):-Q(113,3840),(1,1):-Q(5,96),(2,1):Q(109,5760)}
    F=add(x,prod(Q(1,2),x,x),prod(Q(1,2),v))
    pf=add(*[prod(c,*([F]*i+[v]*j)) for (i,j),c in p.items()])
    N=add(prod(2,B,a),prod(-2,C),prod(D,diff(add(p,prod(-1,pf)),0)))
    Nx=add(prod(diff(N,0),D),prod(-1,N,diff(D,0)))
    Nv=add(prod(diff(N,1),D),prod(-1,N))
    Nvv=add(prod(diff(Nv,1),D),prod(-2,Nv))
    for A,k,d,mx in [(N,5,1,[4,2]),(Nx,4,2,[171,24]),(Nv,3,2,[39,7]),(Nvv,1,3,[293,19])]:
        assert min(i+2*j for i,j in A)>=k
        bounds=[sum(abs(u)*r**(i-k if k>1 else max(0,i-1))* (int(j==0) if k>1 else Q(1,10)**(j-int(i==0))) for (i,j),u in A.items())/den**d for r,den in [(Q(1),1),(Q(3,2),4)]]
        assert all(a<b for a,b in zip(bounds,mx))
def jetwindow(t,J):
    """Rigorous W window for normalized t, J>=20. Relative width O(J^-5)."""
    from phasefast import _pi
    if not isinstance(t,(int,Q)) or not 1<=t<=2 or not isinstance(J,int) or J<20:
        raise ValueError('exact normalized t, integer J>=20 required')
    n=J.bit_length()
    d=6*n+16
    p,q=_pi(d)
    a,b=profile(t,d)
    l=max(Q(J),J+a-q*q/(3*J)-Q(1000,J*J))
    u=min(Q(J+3),J+b-p*p/(3*J)+Q(1000,J*J))
    m=n+16
    z=coefficient(t,m,4*m+96)
    vl,vu=(2*p/u)**2,(2*q/l)**2
    e,f=mul((vl,vu),(z[0]-u/12,z[1]-l/12))
    pad=11000*vu*vu
    left=max(l,J+a+e+19*l*vl*vl/720-pad)
    right=min(u,J+b+f+19*u*vu*vu/720+pad)
    assert left<=right
    return (2*p/right)**2,(2*q/left)**2

def test():
    weights()
    if not __debug__:raise RuntimeError('enable assertions')
    ts=[Q(1),Q(5,4),Q(3,2),Q(2)]
    for m in range(6,99):
        c,q=_coeff(m)
        assert [Q(x,q) for x in c]==polis(m)[0]
    z=[coefficient(t) for t in ts]
    f=[profile(t,90) for t in ts]
    for i,t in enumerate(ts):
        meet(z[i],coefficient(t,44,256))
        print(t,*(float(x) for x in z[i]),float(z[i][1]-z[i][0]))
    meet(z[0],z[-1])
    U,V=[],[]
    a,b=log_interval(Q(2),128)
    for i in [1,2]:
        l,u=log_interval(ts[i],128)
        U.append(sub(sub(f[i],f[0]),(-u/a,-l/b)))
        V.append(sub(z[i],z[0]))
    det=sub(mul(U[0],V[1]),mul(U[1],V[0]))
    inside(z[0],'-0.12660114095095730','-0.12660114095095725')
    inside(V[1],'4.32803705e-8','4.32803706e-8')
    inside(det,'1.2212961e-16','1.2212962e-16')
    for k in [*U,*V,det]:print(*(float(x) for x in k))
    for J,mode in [(8,'auto'),(8,'fast'),(20,'plain'),(64,'auto')]:
        st=[0,0,0]
        out=solve(1,J,40,mode,st)
        assert st[2]>0 and out==solve(1,J,40,mode)
        if J<9 or mode=='plain':
            pair=[0,0]
            assert out==inverse(1,J,40,mode,pair) and st[:2]==pair
            if mode=='plain':assert 0<st[0]<=st[2]*(J+6)
    # Compare with direct inverse trials, with no phase shortcut.
    from phasefast import _pi
    def root(x):
        h=1<<104
        return Q(isqrt(x.numerator*h*h//x.denominator),h)
    p,q=_pi(104)
    jmax=0
    for i,t in enumerate(ts):
        for J in [20,23,32,64,128,256,512,1024,2048]:
            l,u,scale=inverse(t,J,88,'plain')
            assert not scale
            meet(jetwindow(t,J),(l,u))
            w=(l,u)
            la=2*p/(root(u)+Q(1,1<<104)),2*q/root(l)
            cd=(1+l/12-19*u*u/720,1+u/12-19*l*l/720)
            r=sub(sub(sub(mul(la,cd),(J,J)),f[i]),mul(z[i],w))
            assert max(map(abs,r))<11000*l*l
            jmax=max(jmax,max(map(abs,r))/(l*l))
            if J>=512:
                h,H=J+f[i][0],J+f[i][1]
                lead=h-q*q/(3*h)+4*q*q*z[i][0]/(h*h)
                high=H-p*p/(3*H)+4*p*p*z[i][1]/(H*H)
                r=mul(sub(la,(lead,high)),(h**3,H**3))
                assert 29<r[0]<=r[1]<32
    assert jmax<1
    print('36 direct comparisons, observed scaled bound below',ceil(jmax))
    for j,limit in zip([10**4,10**6,10**10,10**20],['6.86e-13','6.87e-23','6.87e-43','6.87e-93']):
        L,U=jetwindow(1,j)
        print('J',j,'relative width',float(U/L-1))
        assert 0<U/L-1<Q(limit)<Q(10**8,j**5)
    print('PASS')
if __name__=='__main__':test()
