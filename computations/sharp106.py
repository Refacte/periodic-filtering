"""Independent remainder checks. Python 3.12 with python-flint 0.9.0.
Run from the research package. See Sharp-review106.md.
"""
from fractions import Fraction as F
from math import comb, factorial, prod
import wiener105 as w
import signs104 as old


def require(v,*data):
    if not v:
        raise ArithmeticError(data)


def data():
    # Repeat the integer enclosure, using the same solver as wiener105.
    w.ctx.prec=800
    w.ctx.cap=w.N
    c,p,m,R=w.endpoints()
    w.ctx.prec=1200
    z=w.B(R.coeff(0))/w.Q
    x,a,k=old.trial(z,w.N)
    y=old.shift(old.mult(x,a,k).log(),2)
    h=old.shift((1+z*w.S([0,0,2,0,-1])).log(),2)
    w.ctx.cap=w.N
    def prop(g,r=0):
        return w.integer_model(g,True).parity(r)
    x,a,k,y,h=prop(x),prop(a,1),prop(k),prop(y),prop(h)
    s=w.W(w.Poly([0,w.L*w.Q//w.H]))
    u=(s*s).center()
    Z=R*u*(2-u)
    g,=w.test('log1',lambda g:[((u*g).exp()-1-Z).cut(2)],[h],w.Q//10**59)
    mu=(u*g.div(2)).exp()
    def alpha(b):
        return c+(p-c)*u+u*(u-1)*b
    b0=(x-c-u*(p-c)).cut(2).divide_fold()
    b,=w.test('rate',lambda b:[w.F0(alpha(b),mu).cut(2).divide_fold().divide_fold()],[b0],w.Q//10**46)
    x=alpha(b)
    A,K=w.test('cycle',lambda A,K:w.cycle(x,c,u,s,A,K),[a.cut(1),k.cut(2)],w.Q//10**33)
    require(A.coeff(0)>w.Q+A.r)
    p0,p1,p2=w.multipliers(x,c,u,s,A,K)
    def char(Y):
        v=(u*Y).exp()
        return [(p0-p1*v+p2*v*v).cut(2)]
    Y,=w.test('logM',char,[y],w.Q//10**22)
    beta=-g*Y.inv()
    require(all(int(z)==0 for z in beta.p.coeffs()[1::2]))
    require(1000*w.size(beta)<2201*w.Q)
    K=w.N//2-1
    den=w.Q*w.L**(2*K)
    B=[beta.coeff(2*k)*w.H**(2*k)*w.L**(2*(K-k)) for k in range(K+1)]
    return B,den,F(beta.r,w.Q),F(w.L**2,w.H**2)


def fall(k,d):
    return factorial(d)*comb(k,d)


def T(n,j):
    return F(1,prod(2*i*(2*n-2*i-1) for i in range(1,j+1)))


def q(m,k):
    if k>m:
        return F(0)
    return F(2**(k-1)*comb(2*m-k-1,m-k),comb(2*m-2,m-1))


def coeff(m,r,B,den):
    # Finite rational weights only. The true row lies within the joint allowance.
    return -sum(q(m,j)*B[j+2*r]*fall(j+2*r,2*r+1)
                for j in range(1,min(m,len(B)-1-2*r)+1))/den


def scaled(a,d):
    u=10**d*a
    return u.numerator//u.denominator


def verify(B,den,E,eta):
    K=len(B)-1
    require(K==515 and eta==F(17689,16384))
    C,err=[],[]
    for j in range(1,10,2):
        k=int(j*eta/(eta-1))
        v=F(-sum(B[i]*fall(i,j) for i in range(j,K+1)),den)
        e=fall(k,j)*eta**(-k)*E
        C.append(v)
        err.append(e)
        print('C',j//2,'in closed 1e-14 units',scaled(v-e,14),scaled(v+e,14)+1)
    require(abs(-C[2]/8-F('.001018902050'))+err[2]/8<F('1.7e-13'))
    require(abs(-C[3]-F('1.826727'))+err[3]<F('4.1e-7'))
    require(-C[2]-err[2]>F('.00815') and -C[2]+err[2]<F('.00816'))
    require(-C[3]+err[3]<F('1.827'))
    for n in range(11,23):
        v=coeff(n,0,B,den)
        z=v-C[0]+C[1]*T(n,1)
        ez=2*err[0]+err[1]*T(n,1)
        y=z-C[2]*T(n,2)
        ey=ez+err[2]*T(n,2)
        slack1=-C[2]/8-2*n*(2*n-3)*abs(z)
        e1=err[2]/8+2*n*(2*n-3)*ez
        slack2=-C[3]-y/T(n,3)
        e2=err[3]+ey/T(n,3)
        sign=-1 if n==11 else 1
        require(min(sign*slack1-e1,sign*slack2-e2,y-ey)>0,n)
        require(z>ez if n==11 or 13<=n<=18 else -z>ez,n)
    print('PASS sharp inequalities 12 to 22 and both failures at 11')
    require(coeff(19,3,B,den)+err[3]<F('-.8'))
    M=254
    J=K-8
    require(2*M>J)
    for m in range(17,M):
        v=coeff(m,4,B,den)
        require(v>err[4] if m==17 else v < -err[4],m)
    print('PASS fourth row through m=253, sign reversal at m=18')
    # On m=M+x construct numerator P and denominator Q of den*F_4.
    def d(j):
        return -B[j+8]*fall(j+8,9)
    P=w.Poly([d(J)])
    Q=w.Poly([1])
    for j in range(J-1,0,-1):
        Q=Q*w.Poly([2*M-j-1,2])
        P=P*w.Poly([2*(M-j),2])+d(j)*Q
    require(len(P)==len(Q)==J)
    require(all(int(p)>0 for p in Q.coeffs()))
    at_zero=coeff(M,4,B,den)
    require(F(int(P[0]),den*int(Q[0]))==at_zero)
    margin=min(F(-int(a),den*int(b)) for a,b in zip(P.coeffs(),Q.coeffs()))-err[4]
    require(margin>0)
    print('PASS m>=254 all',len(P),'coefficients, negative margin exceeds',
          scaled(margin,6)-1,'millionths')


def weight(n,m,j):
    return F(prod(2*(m-n+i) for i in range(1,j+1)),
             prod(2*m-2*i+1 for i in range(1,j+1)))


def bounds():
    delta=F(1305,16384)
    a=delta**2/(1+delta**2)
    pi0=F(314,100)
    require(317*delta**2>2 and (1+delta)/delta>13)
    require((F('2.201')/delta)**2*13/(12*pi0)<F('16.24')**2)
    x=F('.252')
    require(1/(4*159*a*(1-a))<x)
    require(1+x+x*x/(2*(1-x/3))<F('1.287'))
    require(F('16.24')*F('1.287')<21)
    print('PASS finite constants for both truncation rules')


def kernel():
    count=0
    for n in range(2,20):
        direct=[F(1)]+[F(0)]*(n-1)
        for m in range(n,2*n+1):
            for p in range(1,n):
                direct[p]+=direct[p-1]/((2*m-2*p-1)*(2*m-2*p+1))
                require(direct[p]==T(n,p)*weight(n,m,p),n,m,p)
                count+=1
    print('PASS',count,'exact cumulative weight checks including p=n-1')
    # Exact positive kernel on single powers, including k>n and p near n.
    eta=F(3,2)
    count=0
    for n in range(2,18):
        for p in range(1,n):
            d=2*p+1
            cut=int(d*eta/(eta-1))
            a=F(1)
            b=F(10**30)
            for k in range(d,cut+8):
                e=(-1)**p*(k*q(n,k)-sum((-1)**j*fall(k,2*j+1)*T(n,j)
                                       for j in range(p)))
                bnew=e*eta**(-k)
                v=e/(fall(k,d)*T(n,p))
                require(0<v<=a and (k<=cut or bnew<=b),n,p,k)
                a,b=v,bnew
                count+=1
    print('PASS',count,'exact damping and finite maximum checks')


if __name__=='__main__':
    bounds()
    kernel()
    verify(*data())
