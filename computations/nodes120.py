"""Validated scalar raw recurrence by online convolution, then finite regular composition."""
from flint import acb as C,arb as B,ctx,acb_poly as P, acb_series as S
import branch120 as br
from time import perf_counter
if not __debug__:raise ValueError
def raw(z,x,n,naive=False):
    # Spatial input is rescaled by 1/64 before the regular substitution.
    step=C(1)/64
    y=-(1-z).sqrt()
    r=(-4*x).exp()
    e=x.exp()
    g=(e+1/e)/2
    b=(e-1/e)/2
    chi=b/g
    d=x*g-b
    den=2+chi
    fields=[[] for _ in range(7)]
    A,T,J,K,E,H,F=fields
    targets=[ [C(0)]*(n+1) for _ in range(5)]
    cols=[(2,4),(3,5),(0,6),(1,6),(0,1)]
    def add(i):
        if naive:
            for vals,(s,t) in zip(targets,cols):
                vals[i]=sum((fields[s][j-1]*fields[t][i-j-1] for j in range(1,i)),C(0))
            return
        # At i = end+1 the larger operand block has just finished.
        p=1
        while p<i and i%p==0:
            l=i-p
            small=[P(v[p-1:2*p-1]) for v in fields]
            large=[P(v[l-1:i-1]) for v in fields] if l!=p else small
            for vals,(s,t) in zip(targets,cols):
                prod=small[s]*large[t]
                if l!=p:prod+=large[s]*small[t]
                for j,c in enumerate(prod.coeffs()[:n+1-i]): vals[i+j]+=c
            p*=2
    power=C(1)
    for i in range(1,n+1):
        power*=y
        p=den+power*(2-chi)
        q=power-1
        u=(1-r*power)*(x*b+den*d)-4*d
        v=(1-r*power)*(x*g+den*x*b-b)-4*x*b
        if i==1:
            a,t=-q/p*step,step
            ep,em,f=C(0),C(0),C(0)
        else:
            add(i)
            ep,em,af,tf,at=(k[i] for k in targets)
            ep*=x/i;em*=x/i
            f=(ep-em)/2-af
            dr=q*at
            er=(1-r*power)*((ep+em)/2+den*f-tf)-4*f
            det=p*v-q*u
            assert abs(det)>0
            a,t=(q*er-v*dr)/det,(u*dr-p*er)/det
        A.append(a);T.append(t)
        J.append(i*(t+a));K.append(i*(t-a))
        E.append(ep+x*(t+a)*e);H.append(em+x*(t-a)/e)
        F.append(f+d*a+x*b*t)
    return A,T
def compose(z,be,h,v,radius):
    # Binomial powers in V=(s/radius)^2, one polynomial for each parity.
    L=len(v[0]);ctx.cap=(L+1)//2+1
    ell=(be/(h*v[1][2]*64**3)).sqrt()
    assert abs(ell-B('1.5608'))<B('.01')
    scale=64*ell*radius
    m=(L+1)//2
    h1=((-be)*S([1,radius**2/h]).log()).exp()
    assert h1.prec>=m
    base=P(h1.coeffs())
    double=(base*base).truncate(m)
    powers=[double]
    while 2**len(powers)<m:powers.append((powers[-1]*powers[-1]).truncate(m))
    def sub(v,n):
        if len(v)==1:return P([v[0]])
        if not v or n==0:return P([])
        i=(len(v)-1).bit_length()-1
        p=1<<i
        if p>=n:return sub(v[:p],n)
        return sub(v[:p],n)+(powers[i].truncate(n-p)*sub(v[p:],n-p)).truncate(n-p).left_shift(p)
    out=[]
    for a in v:
        coeff=[C(0)]
        p=C(1)
        for u in a:
            p*=scale
            coeff.append(u*p)
        even=sub(coeff[::2],L//2+1)
        odd=(base*sub(coeff[1::2],m)).truncate(m)
        out.append([even[i//2] if i%2==0 else odd[i//2] for i in range(L+1)])
    return out
def trial(m,j,N,rho,rad,L,digits,verbose=False):
    start=perf_counter()
    ctx.dps=digits+30
    z=br.node(j,N,B(rho))
    x,b,h=br.solve(z,m,digits)
    u=raw(z,x,L)
    if verbose:
        print('raw',j,L,perf_counter()-start, max(t.rad() for a in u for t in a).str(6),flush=True)
    v=compose(z,b,h,u,B(rad))
    wid=sum(t.rad() for row in v for t in row)
    if verbose:print('node',j,L,perf_counter()-start,wid.str(6),v[1][1].str(6),v[1][-1].str(5),flush=True)
    return wid,v

def checknode(j,models=None):
    if models is None:models=br.model()
    wid,v=trial(models,j,768,'.00015','.0082',2001,2250)
    assert wid<B('1e-995'),wid.str(7)
    assert sum(abs(t) for row in v for t in row)<B('.131')
    assert all(row[0].is_zero() for row in v)
    print('PASS node',j,'degree 2001 in both components, scaled error < 1e-995',wid.str(6),flush=True)
    return v
if __name__=='__main__':
    import sys
    models=br.model()
    for j in (list(map(int,sys.argv[1:])) or [0,145,384]):checknode(j,models)
