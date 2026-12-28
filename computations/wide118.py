"""Wider chart estimates from analytic remainders of pole-scaled raw coefficients."""
from flint import acb as C,arb as R,ctx
from math import factorial
from pathlib import Path
from hashlib import sha256
import re
ctx.prec=224
if not __debug__: raise RuntimeError
def inputs():
    # Recorded analytic inputs. Replay gauge117.py in its own regression.
    blob=Path("gauge117.log").read_bytes()
    assert sha256(blob).hexdigest()=="4b31cbd8103af8c3252e2676317c5c886d1910f60298176cb00697f173802c85"
    rows=blob.decode("utf-8-sig").splitlines()
    i=next(j for j,t in enumerate(rows) if t.startswith("disk .01 "))
    _,a,b,t,_,_,ell,_=map(R,re.findall(r'\[[^\]]+\]',rows[i]+rows[i+1]))
    assert a<R('.012443') and b<R('.00962') and t<R('.003306') and ell<R('.03205')
    assert (2*R('.20524846')).rsqrt()<R('1.5608')
    root=R('.957504')
    f=lambda a:(2*a).tanh()-a
    assert f(root-R('1e-7'))>0 and f(root+R('1e-7'))<0
    line=next(row for row in rows if row.startswith('disk .05 '))
    assert R(re.findall(r'\[[^\]]+\]',line)[1])<R('.065980')
    print('PASS certified parameter inputs and critical bracket')

def chart(D,s,M,low=None):
    D,s=R(D),R(s)
    L=-(1-D).log()
    assert 0<D<R('.05') and L<2*D and 2*D-L>s*s
    if low is None:
        aerr=R('.065980')*(D*20)+R('.0000001')
        X=s
    else:
        assert D<R('.01')
        ratio=D*100
        aerr=R('.012443')*ratio+R('.0000001')
        ell=R('1.5608')+R('.03205')*ratio
        beta=R('.5')+R('.00962')*ratio
        X=ell*s*(-beta*(1-s*s/(2*D-L)).log()).exp()
    def boxes():
        k=8
        for i in range(k):
            for j in range(k):
                a=C(R('.957504')+(2*i+1-k)*aerr/k+R(0,(aerr/k).upper()),
                    (2*j+1-k)*aerr/k+R(0,(aerr/k).upper()))
                yield cell(a)
    def cell(a):
        c=a.tanh(); r=(-4*a).exp()
        b=a.sinh(); g=a.cosh()
        d=a*g-b; p,q=2+c,2-c
        u0=a*b-q*d; u1=-r*(a*b+p*d)
        v0=d-q*a*b; v1=-r*(d+p*a*b)
        det0=2*c*d+(c*c-3)*a*b
        assert abs(a)<1 and R(1).sinh()<R('1.18') and R(1).cosh()<R('1.55')
        A1=(2+D)/(abs(2*c)-abs(q)*D)
        assert abs(2*c)>abs(q)*D 
        f=[];g0=[]
        for i in range(4):
            # cosine and removable quotient by direct Taylor division
            h=(b if i%2==0 else g)*a**i/factorial(i)
            f.append(h if i==0 else h-f[i-1])
            g0.append((g if i%2==0 else b)*a**i/factorial(i))
        def monomial(i,j,sign):
            t=g0[i]+(c+2*sign)*f[i]
            v=t*a**j/factorial(j)
            if j:v-=f[i]*a**(j-1)/factorial(j-1)
            return v
        def tensor(sign):
            return [abs(monomial(i,j,sign)).upper() for i,j in [(2,0),(1,1),(0,2),(3,0),(2,1),(1,2),(0,3)]]
        Hm=tensor(-1); Hp=tensor(1)
        return [A1,abs(c),abs(q),abs(p),abs(r),abs(u0),abs(u1),abs(v0),abs(v1),*Hm,*Hp,-abs(c),-abs(det0)]
    vals=[max(v.upper() for v in col) for col in zip(*boxes())]
    A1,chi,qq,pp,rrad,uu0,uu1,vv0,vv1=vals[:9]
    Hm=vals[9:16]; Hp=vals[16:23]
    clow,detlow=-vals[23],-vals[24]
    assert detlow>0 and clow>0
    # Fixed denominator for all nonnegative scaled series, operations in integers.
    S=1<<512
    def up(t):return int((t*S).upper().ceil().unique_fmpz())
    def rnd(k,den=S):return (k+den-1)//den
    def conv(u,v):return sum(x*y for x,y in zip(u[1:],v[:0:-1]))
    A=[0,up(A1*X)];T=[0,up(X)]
    Y=[0,A[1]+T[1]]
    AA=[0,0];TT=[0,0];YY=[0,0];J=[0,0]
    mindet=R(1);minratio=R(1)
    for n in range(2,M+1):
        # constraints on x=z^n, normalized pencil at x/z
        w=(n-1)*L/2
        m=(n-1)*(2*D-L)/2
        assert w<R.pi()
        xmax=((n*L)/2).exp()
        second=1-rrad*(((n+1)*L)/2).exp()
        if n%2==0:
            first=(1+(-w).exp())*(w/2).cos()
        else:
            first=1-(-m).exp()
        den=(detlow*first*second).lower()
        assert den>0 and second>0
        mindet=mindet.min(den);minratio=minratio.min(second)
        aa,at,tt=[rnd(conv(U,V)) for U,V in ((A,A),(A,T),(T,T))]
        aaa,aat,att,ttt=[rnd(conv(U,V)) for U,V in ((A,AA),(T,AA),(A,TT),(T,TT))]
        j=rnd(conv(YY,YY)+6*conv(Y,J),24*S)
        J.append(j);AA.append(aa);TT.append(tt);YY.append(aa+2*at+tt)
        if low is not None and n<=len(low):
            f=X**n/D**((n-1)//2)
            aa1,tt1=low[n-1]
            an=up(aa1*f);tn=up(tt1*f)
        else:
            rr=rrad*xmax
            tools=[aa,at,tt,aaa,aat,att,ttt]
            rest=R('1.55')*(1+rr)+R('1.18')*(qq+rr*pp+4*(1+rr))
            b0=(sum((l+rr*z)*k for l,z,k in zip(Hm,Hp,tools))+rest*j)/S
            if n%2==0:
                fq=(w/2).tan()+D/(w/2).cos()
                fp=pp+qq*(1+D)
                fp=fp/(1+(-w).exp())/(w/2).cos()
            else:
                fq=(2+D)/first
                fp=(2*chi+(qq*D))/first+qq*(1+D)
            fq=fq/(detlow*second)
            fp=fp/(detlow*second)
            an=up(fq*(b0+(vv0+vv1*xmax)*at/S))
            tn=up(fp*b0+fq*(uu0+uu1*xmax)*at/S)
        A.append(an);T.append(tn);Y.append(an+tn)
        assert Y[-1]<S,n
    assert mindet>R('.005') and minratio>R('.54')
    if low is not None:return R(sum(Y))/S
    return [R(0)]+[R(Y[i])/(S*X**i)*D**((i-1)//2) for i in range(1,M+1)]
def seed(L=45,m=128):
    # Scaled raw coefficients of the triangular recursion.
    from flint import arb_series as S
    import cycle104 as cy
    assert sha256(Path("rawlog103.py").read_bytes()).hexdigest()=="d5edf848710e7dbb9f4d797d7b670ea5dda83d4047ea0dc4d35df41eee9b2b27"
    assert sha256(Path(cy.__file__).read_bytes()).hexdigest()=="cf343c9fbe128f68e3fa3e3c4359ba6d21751014be3961b0c0863a74aaa9b27f"
    src=Path("rawlog103.py").read_text(encoding='utf-8-sig')
    src=src[src.index("    one=S"):src.index("    return [T[2*k+1]")]
    def need(p,*args):
        if not p:raise ArithmeticError(args)
    ns=dict(S=S,B=R,ctx=ctx,check=need)
    exec("def raw(N,cap,a0):\n"+src.replace("ns['a']","a0")+"    return A,T\n",ns)
    a,_,_=cy.roots(300)
    ctx.cap=m+L+4
    A,T=ns['raw']((L-3)//2,ctx.cap,a)
    W=chart('.027','.001',L)
    assert len(A)==len(T)==len(W)==L+1
    ctx.prec=224
    assert all(w<R("1e34") for w in W)
    print("PASS normalized raw coefficient bounds below 1e34 on .027 through degree",L)
    return A,T,W,m

def low(seed_data,D):
    D=R(D)
    A,T,W,m=seed_data
    L=len(W)-1
    u=D/R('.027')
    assert u<1
    def norm(x,k):
        assert x.prec>=m
        return sum(abs(x[j])*D**j for j in range(m))+W[k]*u**m/(1-u)
    out=[(norm(A[k],k).upper(),norm(T[k],k).upper()) for k in range(1,L+1)]
    ctx.prec=224
    return out

if __name__=='__main__':
    inputs()
    initial=seed()
    for D,s,M,target in [
        ('.009','.032',641,'.139'),('.009','.035',641,'.157'),('.009','.036',641,'.191'),
        ('.008','.039',641,'.189'),('.007','.040',641,'.207'),('.006','.040',641,'.223'),
        ('.006','.032',951,'.149')]:
        res=chart(D,s,M,low(initial,D))
        assert res<R(target)
        print('PASS mesh',D,'spatial',s,'degree',M,'bound',res.str(10),'<',target)

