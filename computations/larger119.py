"""Real degree-229 transfer and its transposed output rows, with Arb arithmetic."""
from pathlib import Path
from flint import arb as B,arb_series as S,ctx
from chain117 import unpack
from prefix114 import mm,inv,mv,vn,mnorm,norm,subst,mid,delayed,curr,final,poly
from math import factorial
import gzip,json,hashlib,sys
if not __debug__:raise ValueError
K,J=229,2450
def dot(a,b):return a[0]*b[0]+a[1]*b[1]
def rowmul(a,M):return dot(a,M[::2]),dot(a,M[1::2])
def rownorm(v):return norm(v[0])+norm(v[1])
def brief(x):return x.str(7)
def inp(f,sha,compressed=False):
    raw=Path(f).read_bytes()
    if compressed:raw=gzip.decompress(raw)
    if hashlib.sha256(raw).hexdigest()!=sha:raise ArithmeticError('wrong data')
    return raw
def main(path,power):
    assert power==11
    inp("trial108/coeff108-1150.txt","8b6a072e150d57b6fc4abe7485ddfd1572e41c50e430650080dd0d1fcb5aa191")
    data,chart=unpack(inp('chain117.json','6fc158fc6f16e10ebe87f60e5ecdf62518b004e9b4812836b305dbb78989b1e8'))
    buf=json.loads(inp(path,'c4a5196e906b9ebd5fd57b3ad38a4d45288c73ad38516c6f20e2d533d7564dbb',True))
    assert [v[0] for v in buf]==list(range(J,-1,-1))
    ctx.prec=340
    r=B(2)**(-power)
    def parse(x):
        assert len(x)==63
        return S([(B(t).mid()*r**j)*2**(18*j) for j,t in enumerate(x)])
    ctx.cap=K+1
    def rescale(t):return S([v*(r*2**16)**j for j,v in enumerate(t.coeffs())])
    a,_,sig,*_=map(rescale,data)
    he=S([r**i/(i+1) for i in range(K+1)])
    c=1-2/(1+(2*a).exp());R=(-4*a).exp()
    P=(S([1]),S([1]),S([c[0].mid()]),S([(c[0]-2*a[0]).mid()]))
    Pinv=inv(P)
    assert mnorm(P)<3 and mnorm(Pinv)<3 and norm(a)<1 and norm(c)<1
    y,T=map(parse,buf[-1][1:3])
    assert norm(y)<2 and norm(T)<1
    assert abs(y[0]-B('1.82134'))<B('.0001') and B('.88')<T[0]<B('.881')
    rows=[[rescale(x) for x in row] for row in chart]
    assert all(sum(norm(x)*B('.034')**i for i,x in enumerate(row))<1 for row in rows)
    # Solve at the actual polynomial position, log quotient via one extra slot.
    def res(u):
        ctx.cap=K+2
        v=S(u.coeffs())
        z=1+r*v*S([0]+he.coeffs())
        hlog=z.log()
        assert hlog.prec>=K+2 and hlog[0].contains(0),(hlog.prec,hlog[0])
        ctx.cap=K+1
        return S([hlog[i+1]/r for i in range(K+1)])/he+sig*((1+r*S([0,1])*he*u)/u).log()-y-J
    u=S([J])
    for _ in range(20):u=mid(u-res(u)*(1+r*S([0,1])*he*u)/(1-sig/u))
    print("time",brief(norm(res(u))),brief(norm(u-J)/J),flush=True)
    assert norm(((1+r*S([0,1])*he*u)/u).log())<10 and norm(1/(u-sig))<B('.001')
    assert norm(res(u))<B('1e-80') and norm(u-J)<J*B('1.1')
    s=u.rsqrt()
    ds=-s*(1+r*S([0,1])*he*u)/(2*(u-sig))
    print('s',brief(norm(s)),flush=True)
    assert norm(s)<B('.02660') and norm(a-a[0].mid())<B('.00062')
    (A,dA),(t,dt)=(poly(row,s) for row in rows)
    x=tuple(map(parse,buf[0][1:3]))
    zJ=mv(Pinv,(A-x[0],t-x[1]))
    dy=mv(Pinv,(dA*ds,dt*ds))
    assert vn(zJ)<B('3.4e-48') and vn(dy)<B('.09')
    assert norm(he)<B('1.001') and norm(sig)<2
    print('radius power',power,'terminal residual',brief(vn(zJ)),'slope',brief(vn(dy)),flush=True)
    cols=[None]*J
    # The block map starts at a variable site i with an independent terminal vector.
    # Store its absolute gain and cumulative gain for unit forcing at each earlier site.
    I=(S([1]),S([]),S([]),S([1]))
    block=I
    prop=cost=B(0)
    oldprop=B(1);oldcost=B(0)
    mxp=B(1);mxc=mxs=mxz=B(0)
    rhs=zJ
    assert vn(x)<1
    for i in range(J-1,0,-1):
        (G,F),D=delayed(x,a,c,R)
        x=tuple(map(parse,buf[J-i][1:3]))
        (g,f),C=curr(x,a,c)
        assert vn(x)<1 and norm(1/(1+x[0]))<10
        assert C[0][0]*C[3][0]-C[1][0]*C[2][0]<B('-.00001') and x[0][0]>B('-.99')
        Ci=inv(C)
        assert mnorm(Ci)<1000 and mnorm(D)<1000
        Q=mm(Pinv,Ci)
        U=mm(Q,mm((-D[0],-D[1],D[2],D[3]),P))
        assert mnorm(U)<1000
        z=mv(Q,(-g-G,F-f))
        cols[i]=(U,z)
        mxz=max(mxz,vn(z))
        dy=mv(U,dy)
        rhs=tuple(u+v for u,v in zip(z,mv(U,rhs)))
        mxs=max(mxs,vn(dy))
        # Block forcing radius via successive products, updated by a scalar bound.
        block=mm(U,block)
        cost=1+mnorm(U)*cost
        b=mnorm(block)
        prop=b*oldprop
        total=cost+b*oldcost
        mxp=max(mxp,prop.upper());mxc=max(mxc,total.upper())
        if (J-i)%16==0 or i==1:
            oldprop=prop;oldcost=total;cost=B(0);block=I
    print('props',brief(mxp),brief(mxc),brief(mxs),brief(mxz),brief(vn(rhs)),flush=True)
    assert mxp<270000 and mxc<B('1.66e8') and mxs<B('.09')
    assert mxz<B('1.2e-49') and vn(rhs)<B('1e-80')
    print('all states, terminal gain, uniform forcing gain',brief(mxp),brief(mxc),flush=True)
    print('max residual',brief(mxz),'max slope',brief(mxs),'last',brief(vn(rhs)),flush=True)
    (G,F),D=delayed(x,a,c,R)
    assert mnorm(D)<100 and norm((2+c-G)/(2+c-T))<B('2.1') and norm(1/(2+c-T))<1
    f,(g1,g2,t1,t2)=final(G,F,T,a,c)
    H=mm((g1,S([-1]),g2,S([])),mm(D,P))
    M=(*mv(H,dy),)
    I0=inv((M[0],t1,M[1],t2))
    assert vn(f)<B('4e-80') and mnorm(I0)<8 and mnorm(H)<10
    assert norm((2+c-T)/(2+c-G))<10
    print('fold residual',brief(vn(f)),'inverse',brief(mnorm(I0)),'response',brief(mnorm(H)),flush=True)
    # Positive sign for Z^229, negative for Z^230. Row maps already include -M^{-1}.
    row=tuple(-he*x/2 for x in mm(I0,H)[:2])
    bias=-he*dot(I0[:2],f)/2
    fore=bias+dot(row,rhs)
    prior=he*y/2
    total=B(0)
    for i in range(1,J):
        U,z=cols[i]
        total+=rownorm(row)
        bias+=dot(row,z)
        row=rowmul(row,U)
    adj=bias+dot(row,zJ)
    assert all((adj-fore)[i].contains(0) for i in range(K+1))
    print('gains',brief(total),brief(rownorm(row)),brief(norm(adj)),flush=True)
    assert total<B('7.7e7') and rownorm(row)<88000
    assert vn([adj])<B('3e-80')
    assert abs(row[0][0])+abs(row[1][0])>58000
    print('row total',brief(total),'terminal',brief(rownorm(row)),'correction',brief(norm(adj)),flush=True)
    for j in [0,47,62,120,180,228,229]:
        print('terminal row',j,brief(abs(row[0][j])+abs(row[1][j])))
    for j in (228,229):
        w=(2*B.pi()**2)**j/factorial(j-1)
        wt=w*(j-1)*(j-2)/(227*226)/B('4503063780.4878928094','1e-8')/r**j
        print('wt',brief(wt),brief(wt*(adj+prior)[j]))
        assert wt<B('7.2e602' if j==228 else '1.28e605')
        assert abs(wt*(adj+prior)[j])<B('1e440')
        assert (-1)**j*wt*(adj+prior)[j]>B('1e437')
        print('readout',j+1,'multiplier',brief(wt),'linearized',brief((-1)**j*wt*(adj+prior)[j]))
    print('forward and transposed residuals agree through',K)
if __name__=='__main__':
    main(sys.argv[1] if len(sys.argv)>1 else 'jets118.gz',int(sys.argv[2]) if len(sys.argv)>2 else 11)
