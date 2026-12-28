"""Positive majorant for Theorem 164. Inputs are the analytic parameter bounds and exact cancellation."""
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
    print('PASS certified parameter inputs and critical bracket')

def bound(D,s,M=641):
    D,s=R(D),R(s)
    L=-(1-D).log()
    assert 0<D<R('.01') and L<2*D and 2*D-L>s*s
    # Wiener estimates at .01 transported down by one vanishing order.
    ratio=D*100
    aerr=R('.012443')*ratio+R('.0000001')
    ell=R('1.5608')+R('.03205')*ratio
    beta=R('.5')+R('.00962')*ratio
    T3=R('.205249')+R('.003306')*ratio
    assert beta<1 and T3<R('.209') and ell<R('1.60')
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
        assert abs(2*c)>abs(q)*D and A1<R('1.5')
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
        # Degree two with the signed tensor
        e=C(R(0,D),R(0,D)); z=-1+e; x=1-e
        a1=(1-z)/(2*c+q*e)
        h=sum((monomial(i,2-i,-1)-r*x*monomial(i,2-i,1))*(a1**i) for i in range(3))
        rhs=(x-1)*a1
        u,v=u0+u1*x,v0+v1*x
        det=(4-q*e)*v-(x-1)*u
        assert abs(det)>0
        a2=abs(((x-1)*h-v*rhs)/det)
        t2=abs((u*rhs-(4-q*e)*h)/det)
        def tensor(sign):
            return [abs(monomial(i,j,sign)).upper() for i,j in [(2,0),(1,1),(0,2),(3,0),(2,1),(1,2),(0,3)]]
        Hm=tensor(-1); Hp=tensor(1)
        return [A1,a2,t2,abs(c),abs(q),abs(p),abs(r),abs(u0),abs(u1),abs(v0),abs(v1),*Hm,*Hp,-abs(c),-abs(det0)]
    vals=[max(v.upper() for v in col) for col in zip(*boxes())]
    A1,a2,t2,chi,qq,pp,rrad,uu0,uu1,vv0,vv1=vals[:11]
    Hm=vals[11:18]; Hp=vals[18:25]
    clow,detlow=-vals[25],-vals[26]
    assert detlow>0 and clow>0
    # Fixed denominator for all nonnegative scaled series, operations in integers.
    S=1<<256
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
        if n==2:
            an=up(a2*X**2);tn=up(t2*X**2)
        elif n==3:
            tn=up(T3*X**3/D)
            assert 2*clow>qq*(xmax-1)
            an=up((1+xmax)*(tn+at)/(2*clow-qq*(xmax-1))/S)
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
    value=R(sum(Y))/S
    assert mindet>R('.004') and minratio>R('.54')
    return value
if __name__=='__main__':
    inputs()
    for D,s,M,v in [('.002','.010',641,'.042'),('.005','.014',1051,'.057'),
        ('.004','.012',1251,'.048'),('.003','.012',1651,'.051'),
        ('.006','.017',951,'.075'),('.006','.018',999,'.084'),('.006','.019',951,'.098'),
        ('.008','.018',641,'.076'),('.008','.020',641,'.092'),
        ('.009','.021',641,'.098'),('.009','.022',641,'.111')]:
        res=bound(D,s,M)
        assert res<R(v)
        print('PASS mesh',D,'spatial',s,'degree',M,'bound',res.str(9),'<',v)
    print('PASS determinants above .004 on the mesh circles and second factors above .54')

