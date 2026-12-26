'''Exact geometric moments and directed integer bounds for the quartic.
Run python -B -S jet93.py. The input for A'/A is from amplitude93.'''
from finite93 import I,S,R,mag,expneg,need,pos,lt,within,threshold
from math import isqrt
def enclose(x):return x if type(x)==I else R(x)
def jet(x):return x if type(x)==J else J(x)
class J:
    # Coefficients of 1, s, s^2 in an expansion in the full rate.
    def __init__(self,x,d=0,b=0):
        self.a,self.d,self.b=map(enclose,(x,d,b))
    def __neg__(x):return J(-x.a,-x.d,-x.b)
    def __add__(x,y):
        if isinstance(y,Poly):return NotImplemented
        y=jet(y)
        return J(x.a+y.a,x.d+y.d,x.b+y.b)
    __radd__=__add__
    def __sub__(x,y):return x+(-y)
    def __rsub__(x,y):return -x+y
    def __mul__(x,y):
        if isinstance(y,Poly):return NotImplemented
        y=jet(y)
        return J(x.a*y.a,x.d*y.a+x.a*y.d,x.a*y.b+x.d*y.d+x.b*y.a)
    __rmul__=__mul__
    def inv(x):
        t=1/x.a
        return J(t,-x.d*t**2,x.d**2*t**3-x.b*t**2)
    def __truediv__(x,y):return x*jet(y).inv()
    def __rtruediv__(x,y):return x.inv()*y
    def __pow__(x,n):
        if n<0:return x.inv()**(-n)
        return J(1) if not n else x*(x**(n-1))
    def sqrt(x):
        pos(x.a)
        u=I(isqrt(x.a.l*S),isqrt(x.a.h*S)+1)
        d=x.d/(2*u)
        return J(u,d,(x.b-d*d)/(2*u))
    def negexp(x):
        u=expneg(x.a)
        return J(u,-x.d*u,(x.d*x.d/2-x.b)*u)

class Poly:
    # Right basis X^i n^j, left basis X^i Z^j
    def __init__(self,x):
        self.c=x if type(x)==dict else {(0,0):jet(x)}
    def __neg__(x):return x*(-1)
    def __add__(x,y):
        if type(y)!=Poly:y=Poly(y)
        a=x.c.copy()
        for k,t in y.c.items():a[k]=a.get(k,0)+t
        return Poly(a)
    __radd__=__add__
    def __sub__(x,y):return x+(-y)
    def __rsub__(x,y):return -x+y
    def __mul__(x,y):
        if type(y)!=Poly:y=Poly(y)
        a={}
        for (i,j),u in x.c.items():
            for (k,l),v in y.c.items():
                key=(i+k,j+l)
                a[key]=a.get(key,0)+u*v
        return Poly(a)
    __rmul__=__mul__
    def __truediv__(x,y):return x*jet(y).inv()
    def __pow__(x,n):
        return Poly(1) if not n else x*(x**(n-1))

def rates(L):
    s=(L/2).negexp();r=s*s
    l=1/(2*(1+s));A=(L*l).negexp()/(1-l+r*l)/L**2
    cells=[];a=b=0
    for u,o in ((l,-1),(l+J(1)/2,1)):
        E=(L*u).negexp();k=(1-r)*A-E/L
        g=o/k;pos(g.a)
        a+=2*g*u*(1-u);b+=2*g*((1-u)**2+r*u*u)
        cells.append((g,u,1/k,E/(3*k*k),E/(2*k*k),L*E/(12*k**3)))
    z=-2*a/(b+(b*b-4*r*a*a).sqrt())
    within(z.a,R(-6,10),R(-5,10))
    return r,A,cells,a,b,z

def orbit_params(L):
    r,A,S,a,b,z=rates(L)
    sig=r*z
    # At one switch, the homogeneous terms divided by inv are
    # l^2, l^2 h, l^2 m^2 + p l^4. The forms l,h,m are linear.
    def forms(v,s):
        x,y=v
        _,u,g,c,d,_=s
        l=(1-u)*x+u*r*y
        j=(r*y-x)*g
        return l,c*l-j,d*l-j
    def row(x,y,w):
        p=t=0
        for s in S:
            for pair,unit in [((x,y),(0,1/r)),((y,w),(1,0))]:
                l,h,m=forms(pair,s)
                L0,H0,M0=forms(unit,s)
                p+=s[0]*(2*l*L0*h+l*l*H0)
                t+=s[0]*(2*l*L0*m*m+2*l*l*m*M0+4*s[5]*l**3*L0)
        return p,t
    def mixed(x,y):
        # Derivative of the quadratic row in direction y.
        plus=row(*(u+v for u,v in zip(x,y)))[0]
        minus=row(*(u-v for u,v in zip(x,y)))[0]
        return (plus-minus)/2
    alpha=1/z,1,z
    alpha2=1/z**2,1,z**2
    kappa=sig,1,1/sig
    P,F=row(*alpha)
    beta=-P/(a/z**2+b+r*a*z**2)
    gamma=-(F+beta*mixed(alpha,alpha2))/(a/z**3+b+r*a*z**3)
    U,V=mixed(alpha,kappa),row(*kappa)[0]
    # Independent expression using the tridiagonal quadratic form of
    # the solution of Hw=forcing, summed as diagonal and nearest edges.
    def gain(E):
        ws=[(E*U/(a*r+b+a),r),(E**2*V/(a*sig**2+b+r*a/sig**2),sig**2)]
        ws.append((-sum(c for c,_ in ws),sig))
        return sum(c*d*(b/2+a*v)*u*v/(r-u*v) for c,u in ws for d,v in ws)
    def true(i,factor=1):
        x=z**i*factor
        y=beta*(x*x-x)
        return x,y,gamma*(x**3-x)-2*beta*y
    return r,A,z,sig,S,forms,gain,true,beta,gamma

def prices(L,K,free):
    r,A,z,sig,S,forms,gain,true,beta,gamma=orbit_params(L)
    t,m=r**K,z**K
    pi=lambda k:r**k*(1-z**k)**2/(1-sig**k)**2
    chi=pi(1) if free else J(1)
    u=1-pi(K)*chi
    d=(chi-1)*(1-t)*(1-m)/(1-t*m)
    theta=[u]
    if K==2:
        theta.append(z*u+z*(1-m)*(u+chi-1)/(z*z+1/r)-(1-z)*d*t/(1-t))
    if free:
        theta.append(d)
    size=len(theta)
    use=range(size)
    # tuples (true first and second, displacement first, second and third,
    # first two displacement differentials in all directions of theta)
    X=Poly({(1,0):J(1)});Z=Poly({(0,1):J(1)})
    def site(i,l):
        x,y,c=true(i,X)
        if l<0:
            h=Z*sig**(-i)
            return x,y,h*(u-1),Poly(0),Poly(0),[(h*int(j==0),0) for j in use]
        k,j=divmod(i,K);w=theta[j];n=Z+k
        j2=-(n*d*w+n*(n-1)*d*d/2)/A
        j3=(n*(n-1)*d*d*w/2+n*(n-1)*(n-2)*d**3/6)/A**2
        ds=[]
        for h in use:
            dw,dd=int(j==h),int(K==h)
            ds.append((dw+n*dd,-n*(d*dw+dd*(w+(n-1)*d))/A))
        return x,y,w+n*d-x,j2-y,j3-c,ds
    Q=C=D=0
    dc=[0]*size;H=[[0]*size for _ in use]
    for l in range(-1,K):
        factors={}
        def total(poly):
            out=0
            for key,val in poly.c.items():
                i,j=key
                if val.a.l==val.a.h==val.b.l==val.b.h==val.d.l==val.d.h==0:continue
                if key not in factors:
                    if l<0:
                        need(j>=2 and i+j<=4)
                        q=z**(-i)*sig**j/r;lt(mag(q.a),1)
                        factors[key]=1/(r*(1-q))
                    else:
                        q=t*m**i;lt(mag(q.a),1);need(0<=j<=4)
                        M=[1/(1-q),q/(1-q)**2,q*(1+q)/(1-q)**3,
                           q*(1+4*q+q*q)/(1-q)**4,
                           q*(1+11*q+11*q*q+q**3)/(1-q)**5]
                        factors[key]=r**l*M[j]
                out+=val*factors[key]
            return out
        V,W=site(l,l),site(l+1,l)
        for s in S:
            weight=s[0]
            (x,xt,xm),(y,yt,_),(h,ht,hm),(j,jt,_),(k,_,_)=(
                forms(v,s) for v in zip(V[:5],W[:5]))
            Q+=weight*total(h*h)
            C+=weight*total(2*h*j+h*h*(ht+xt)+2*h*x*ht)
            D+=weight*total(
                2*h*k+j*j+
                2*h*j*(ht+xt)+h*h*(jt+yt)+2*(j*x+h*y)*ht+2*h*x*jt+
                h*h*(hm+xm)**2+2*h*x*(hm*hm+2*hm*xm)+x*x*hm*hm+
                s[5]*h*h*(h*h+4*h*x+6*x*x))
            ds=[]
            for a in use:
                dh,dht,_=forms((V[5][a][0],W[5][a][0]),s)
                dj,_,_=forms((V[5][a][1],W[5][a][1]),s)
                ds.append(dh)
                dc[a]+=weight*total(2*(dh*j+h*dj)+2*dh*(h*(ht+xt)+x*ht)
                                  +h*(h+2*x)*dht)
            for a in use:
                for b in use:
                    H[a][b]+=weight*2*total(ds[a]*ds[b])
    mat=[[jet(x).a for x in row]+[jet(dc[i]).a] for i,row in enumerate(H)]
    for i in use:
        h=mat[i][i];pos(h)
        mat[i]=[v/h for v in mat[i]]
        for j in use:
            if i!=j:mat[j]=[v-mat[j][i]*w for v,w in zip(mat[j],mat[i])]
    move=sum(jet(dc[i]).a*mat[i][-1] for i in use)/2
    pos(move)
    x,y,c=true(-K)
    # Only zeroth order is used for the last output.
    return Q*x*x/t,(C*x**3+2*Q*x*y)/t,((D-gain(u-1)-J(move))*x**4+3*C*x*x*y+Q*(y*y+2*x*c))/t

def show(name,x):
    b=10**10
    v=x.l*b//S
    need(v*S<x.l*b and x.h*b<(v+1)*S,name,x)
    print('PASS',v,'< 10^10 *',name,'<',v+1)
def proof():
    from amplitude93 import proof as amplitude
    alpha=amplitude()
    l=1147479794811413773671267222328878208852
    a=R(l,10**39);b=R(l+1,10**39)
    pos(threshold(a));pos(-threshold(b))
    L=J(I(a.l,b.h),1)
    z=rates(L)[-1]
    eta=z.d/z.a
    show('eta',eta)
    for fr in (False,True):
        q,c,d=prices(L,1,fr)
        Q,C,D=prices(L,2,fr)
        A=Q-q;B=C-c;F=(D-d).a
        need(A.a.l<=0<=A.a.h)
        shift=-B.a/A.d
        tau=alpha*shift**2-(A.b*shift**2+B.d*shift+F)/A.d
        target=1053969805311 if fr else 975760515050
        within(tau,R(target,10**10),R(target+1,10**10))
        for name,v in [('shift',shift),('gap2_second',2*A.b),('gap3_prime',B.d),('gap4',F),('tau',tau)]:
            show(('free ' if fr else 'prescribed ')+name,v)
if __name__=='__main__':proof()
