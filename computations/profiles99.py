'''Interval proof for the transition profiles on 0 < s <= 2.
Run beside drift99.py with Python 3.12 and python-flint 0.9.0.
All algebra is triangular. Exact low-order compatibility is proved in
the manuscript. The inclusions of zero check the implementation.
'''
from pathlib import Path
from flint import arb as B,arb_series as P, ctx
def need(ok):
    if not ok:raise ArithmeticError
def setup(N):
    global a,A,K,W,rho,r,chi,X,C,S,M,bd,kap
    ns={}
    src=Path("drift99.py").read_text().split("print('PASS critical")[0]
    exec(src.replace('prec=290','prec='+str(N*6+500)).replace('range(110)','range('+str(N*5+370)+')'),ns)
    a,A,K,W,rho=[ns[j] for j in ('a','A','K','W','gamma')]
    rho=rho*3/2
    r=(-4*a).exp();chi=a.tanh()
    C=(a.exp()+(-a).exp())/2;S=(a.exp()-(-a).exp())/(2*a)
    sp=(C-S)/a
    def mat(x):
        k=4/(1-r*x)-2-chi
        return 2*(1+x)+chi*(1-x),x-1,(1-r*x)*(S-k*sp),(1-r*x)*(sp-k*S)
    M=[mat(1),mat(-1)]
    u,v,b,c=mat(0)
    bd=-(u*c-v*b)
    kap=M[1][2]*ns["D"]
    ctx.cap=N+5
    x=P([0,1]);v=P([1])
    for i in range(15):
        v=v-(1/v+rho*x*v.log()-1-x)/(-1/v**2+rho*x/v)
    V=v.sqrt()
    X=[P([1])]
    for j in range(N+3):X.append(X[-1]*V)
def expr(f,g):
    h=1+f
    ep=(a*(g+h)).exp();em=(a*(g-h)).exp()
    Z=(ep-em)/(2*h)
    return (ep+em)/2+(2+chi-g)*Z,Z*4
def dot(y,n):
    return (-1)**n*sum(y[i]*X[i][(n-i)//2] for i in range(1+(n+1)%2,n+1,2))
def solve(N):
    setup(N)
    f=[B(0)]*(N+4);g=f[:]
    def residual(j):
        ctx.cap=j+1
        H=P(f[:j+1]);T=P(g[:j+1])
        U,V=expr(H,T)
        Y=(1+H)*T
        return (2+chi)*H[j]+(2-chi)*dot(H,j)-Y[j]+dot(Y,j),(U[j]-V[j]-r*dot(U,j))/a**2
    def fill(n,t):
        f[n]=g[n]=f[n+1]=g[n+1]=B(0)
        u,v,b,c=M[1]
        R,L=residual(n)
        f[n]=A*t-R/u;g[n]=t
        u,v,b,c=M[0]
        R,L=residual(n+1)
        g[n+1]=(b*R-u*L)/(u*c-v*b);f[n+1]=(-R-v*g[n+1])/u
        u,v,b,c=M[1];R,L=residual(n+2)
        return L-b*R/u
    for n in range(1,N,2):
        t=1/(2*W).sqrt() if n==1 else B(0)
        q=fill(n,t)
        if n<=3:need(q.contains(0))
        else:
            t=q/(kap*(n-3)/2)
            need(fill(n,t).contains(0))
    ctx.cap=N+5
    return f[:N+1],g[:N+1]

def flow(Y,n):
    ctx.cap=n+2
    xx=P([0,1])
    v=P([1])
    for _ in range(13):
        v=v-(1/v+rho*xx*v.log()-1-xx)/(-1/v**2+rho*xx/v)
    d=v.sqrt()
    return Y(P([0]+[z for w in d.coeffs() for z in [-w,0]][:n]))
def build(n,k):
    global h,t,U,V,cw,L,N1,L2,N2,R0,R1,J,P0
    ctx.cap=k+2
    # create fresh high order polynomials
    h=P(f);t=P(g)
    U,V=expr(h,t)
    cw=U-(2+chi-t)*V/4
    L=a*(1+h)*V/4+(2+chi-t)*(a*cw-V/4)/(1+h)
    N1=a*U-V/4
    L2=(4*a*cw-V)/(1+h)
    N2=a*V
    d=(1+h)*t
    R0=(2+chi)*h-d+flow((2-chi)*h+d,k+1)
    R1=(U-V-r*flow(U,k+1))/a**2
    B=a*(1+h)
    c=(B.exp()+(-B).exp())/2
    w=(B.exp()-(-B).exp())/(2*B)
    J=((1+h)**2+(chi-t)**2-4)*w+2*(chi-t)*(c-w)/a

f,g=solve(210)
build(210,470)
def certify():
    need(rho>1 and rho<2 and B('.95')<a<1 and r<B('.03') and bd>2)
    for z in [f,g]:need(sum(abs(y)*B('.27')**i for i,y in enumerate(z))<B('.60'))
    scale=[B(0)]+[2**(B(i)/2)/(B(i)/2).gamma() for i in range(1,473)]
    need(sum(scale[i]*4**i for i in (471,472))*2*10**5<B('1e-35'))
    need(all(R0[i].contains(0) and R1[i].contains(0) for i in range(1,211)))
    need(sum((abs(R0[i])+abs(R1[i]))*scale[i] for i in range(211,471))<B('1e-18'))
    print('PASS analytic radius, residual enclosures through 210 and high defect below 1e-18')
    weights=[B('.25'),B('.65'),B('.59'),B(1)]
    G=[[B(0)]+[(B(105)-B(o)/2).gamma()/(B(105)-B(o)/2+B(j)/2).gamma() for j in range(1,61)] for o in (0,1)]
    for cell in range(80):
        x=B(cell+1)/40
        I=(B(cell)/40).union(x)
        for i in (0,1):
            y=(-1 if i else 1)*(-I).exp()
            v,u,w,m=[(a0+b0-y*(b0-a0))/2 for a0,b0 in zip(M[0],M[1])]
            rat=(x/(1-(-x).exp()) if i else 1/(1+y))/(bd*(1+r*y))
            need((abs(m)+abs(u))*rat<10 and (abs(w)+abs(v))*rat<10)
            rs=[B(0),B(0)]
            for j in range(1,61):
                b=j%2;ind=i^b
                expo=(j+1)//2-1 if i else j//2
                weight=x**expo*G[ind][j]
                for l,(q,Y,Z) in enumerate([(t,L,L2),(h,N1,N2)]):
                    hh=(y-1)*q[j];cc=((1-r*y)*Y[j]-Z[j])/a**2
                    for num,val in enumerate([m*hh-u*cc,-w*hh+v*cc]):
                        rs[num]+=abs(val*rat)*weight*weights[2*ind+l]/weights[2*i+num]
            need(max(v.upper() for v in rs)<B('.86'))
    print('PASS high derivative through degree 60 on 80 real cells')
    for j in range(128):
        s=(B(j)/64).union(B(j+1)/64)
        for q0 in (1,2):
            q=B(q0)/2
            for z in [t,J]:
                v=B(0)
                for n in range(q0+2*((470-q0)//2),q0-1,-2):
                    p=B(n)/2
                    v=p*z[n]+s*v/(p+1+rho*s)
                need(v>B('.005'))
    print('PASS center and determinant polynomials on 128 cells')
certify()