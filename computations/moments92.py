'''Independent finite sums for Theorems 45 and 46, in last-lag coordinates.
Run python -B -S moments92.py. Uses integers, no third-party packages.
'''
from math import isqrt, factorial
S=10**60
def need(q):
    if not q: raise ArithmeticError("unresolved interval test")

class I:
    def __init__(self,l,h=None):
        self.l=l
        self.h=l if h is None else h
        need(isinstance(l,int) and isinstance(self.h,int) and l<=self.h)
    def __neg__(self):return I(-self.h,-self.l)
    def __add__(self,y):
        if isinstance(y,int):return self+R(y)
        if not isinstance(y,I):return NotImplemented
        return I(self.l+y.l,self.h+y.h)
    __radd__=__add__
    def __sub__(self,y): return self+(-y)
    def __rsub__(self,y):return -self+y
    def __mul__(self,y):
        if isinstance(y,int):return I(min(self.l*y,self.h*y),max(self.l*y,self.h*y))
        if not isinstance(y,I):return NotImplemented
        c=[p*q for p in (self.l,self.h) for q in (y.l,y.h)]
        return I(min(c)//S,-(-max(c)//S))
    __rmul__=__mul__
    def inv(self):
        need(self.l*self.h>0)
        return I(S*S//self.h,-(-S*S//self.l))
    def __truediv__(self,y):return self*(R(y) if isinstance(y,int) else y).inv()
    def __rtruediv__(self,y):return self.inv()*y
    def __pow__(self,n):
        if n<0:return self.inv()**(-n)
        if n==0:return R(1)
        return self*(self**(n-1))
    def sqrt(self):
        need(self.l>0)
        return I(isqrt(self.l*S),isqrt(self.h*S)+1)
def R(n):return I(n*S)
def expneg(x):
    need(0<=x.l<=x.h<=2*S and 2**65*S<factorial(65))
    z=R(1)
    for i in range(64,0,-1):z=1-z*x/i
    return z+I(-1,1)

def parameters(L):
    s=expneg(L/2)
    r=s*s
    l=1/(2*(1+s))
    ld=s/(4*(1+s)**2)
    E=expneg(L*l)
    F=1-(1-r)*l
    A=E/(L*L*F)
    Ad=A*(-l-L*ld-2/L-(-(1-r)*ld-r*l)/F)
    a=b=ad=bd=R(0)
    cells=[]
    for u,o in [(l,-1),(l+R(1)/2,1)]:
        E=expneg(L*u)
        k=(1-r)*A-E/L
        kd=r*A+(1-r)*Ad+E*(u+L*ld)/L+E/L**2
        need((o*k).l>0)
        cells.append((u,k,E,o/k))
        W=o*2/k
        p=u*(1-u)
        g=(1-u)**2+r*u*u
        a+=W*p
        b+=W*g
        ad+=W*((1-2*u)*ld-p*kd/k)
        bd+=W*(2*(r*u-1+u)*ld-r*u*u-g*kd/k)
    return r,A,a,b,ad,bd,cells

def residual(n):
    _,_,a,b,*_=parameters(I(n))
    return b-2*a
lo,hi=1147*S//1000,1148*S//1000
need(residual(lo).l>0 and residual(hi).h<0)
while hi-lo>S//10**41:
    c=(lo+hi)//2
    h=residual(c)
    if h.l>0:lo=c
    else:
        need(h.h<0)
        hi=c
L=I(lo,hi)
r,A,a,b,ad,bd,cells=parameters(L)
need((b-2*a).l<=0<=(b-2*a).h)
z=-2*a/(b+(b*b-4*r*a*a).sqrt())
need(-S<z.l and z.h<0)
def jet(x,y,u,v):
    # Coefficients of degree 2 and 3 of L at displacement (x,y)t+(u,v)t^2
    q=t=0
    for p,k,E,g in cells:
        d=x*(1-p)+y*(r*p)
        w=u*(1-p)+v*(r*p)
        vel=-d*(1/k)
        q+=d*d*g
        t+=(2*d*w+d*vel*(r*y-x)+d*vel*vel*(E/3))*g
    return q,t

def pol(x,y,u,v):
    # DT(x,y)[u,v] by polarization
    return (jet(x+u,y+v,0,0)[1]-jet(x-u,y-v,0,0)[1])/2-jet(u,v,0,0)[1]
beta=-(pol(1/z,1,0,1)/r+pol(1,z,1,0))/(a/z**2+b+r*a*z**2)

class P:
    # coeffs of n^d X^j, where X = z^(Kn)
    def __init__(self,val):
        self.c=val if isinstance(val,dict) else {(0,0):val}
    def __add__(self,p):
        if not isinstance(p,P):p=P(p)
        c=self.c.copy()
        for k,v in p.c.items():c[k]=c.get(k,0)+v
        return P(c)
    __radd__=__add__
    def __neg__(self):return self*(-1)
    def __sub__(self,p):return self+(-p)
    def __rsub__(self,p):return -self+p
    def __mul__(self,p):
        if not isinstance(p,P):p=P(p)
        c={}
        for (i,j),x in self.c.items():
            for (l,k),y in p.c.items():
                key=i+l,j+k
                c[key]=c.get(key,0)+x*y
        return P(c)
    __rmul__=__mul__
    def __truediv__(self,n):
        return self*(R(1)/n)
    def total(self,K):
        acc=0
        for (d,j),value in self.c.items():
            q=r**K*z**(K*j)
            need(-S<q.l and q.h<S and d<=3 and j<=3)
            acc+=value*[1/(1-q),q/(1-q)**2,q*(1+q)/(1-q)**3,
                        q*(1+4*q+q*q)/(1-q)**4][d]
        return acc
n=P({(1,0):R(1)})
X=P({(0,1):R(1)})

def cost(K,w):
    d=w[K] if len(w)>K else R(0)
    x=z**(-K)
    e=w[0]-x
    f=r*z*e
    g=-beta*(x*x-x)
    q,t=jet(f,e,r*z*g,g)
    left=q/r/(1-r*z*z)
    pure=jet(f,e,0,0)[1]
    third=((t-pure)/(1-r*z**2)+pure/(1-r*r*z**3)+
           pol(f,e,x/z,x)/(1-r*z))/r
    def coord(i):
        j,l=divmod(i,K)
        p=n+j
        true=X*z**(i-K)
        return (w[l]+d*p-true,
            -(p*w[l]+p*(p-1)*d/2)*(d/A)-beta*(true*true-true),true)
    for i in range(K):
        a0,b0,x0=coord(i)
        a1,b1,x1=coord(i+1)
        q,t=jet(a0,a1,b0,b1)
        t+=pol(a0,a1,x0,x1)
        left+=q.total(K)*r**i
        third+=t.total(K)*r**i
    return left/r**K,third/r**K

def solve(K,free):
    dim=K+free
    u=[R(0)]*dim
    def val(row):return cost(K,row)[0]
    f=val(u)
    M=[[R(0)]*(dim+1) for _ in u]
    for i in range(dim):
        def row(j,t):
            return [R(int(l==i)+t*int(l==j)) for l in range(dim)]
        p=val(row(i,0))
        t=val([R(-int(i==l)) for l in range(dim)])
        M[i][-1]=(t-p)/2
        for j in range(dim):
            M[i][j]=val(row(j,1))-p-val([R(int(l==j)) for l in range(dim)])+f
    for i in range(dim):
        need(M[i][i].l>0)
        M[i]=[v/M[i][i] for v in M[i]]
        for j in range(dim):
            if i!=j:M[j]=[v-M[j][i]*s for v,s in zip(M[j],M[i])]
    sol=[row[-1] for row in M]
    return (*cost(K,sol),sol[0]*z**K-1)
def show(name,x):
    base=10**13
    v=x.l*base//S
    need(v*S < x.l*base and x.h*base < (v+1)*S)
    print('PASS',v,'< 10^13 *',name,'<',v+1)
show('rate',L)
# b/a = 1/mu + r*mu and b=2*a at the threshold, z=-mu.
eta=(r*z-(bd-2*ad)/a)/(-1/z+r*z)
need(eta.l>0)
show('eta',eta)

# Conditional fourth order gain, with e now the seam displacement
def cubicRow(x,y,w):
    return pol(x,y,0,1)/r+pol(y,w,1,0)
s=r*z
V=cubicRow(s,1,1/s)
U=cubicRow(1/z+s,2,z+1/s)-cubicRow(1/z,1,z)-V
need(U.h<0 and r.h<(-z).l)
show('U',U)
show('V',V)
def gain(e):
    # independent integration of the two forcing modes
    c=[(e*U,r),(e**2*V,s*s)]
    sol=[(y/(a*u+b+r*a/u),u) for y,u in c]
    sol.append((-sum(k for k,_ in sol),s))
    g=0
    for k,u in sol:
        for t,v in c:
            need(-S<(u*v/r).l and (u*v/r).h<S)
            g+=k*t*u*v/(r-u*v)
    return g/2

for free in (False,True):
    q,t,e1=solve(1,free)
    q2,t2,e2=solve(2,free)
    need((q-q2).l<=0<=(q-q2).h)
    C=t2-t
    J=2*q*(bd-2*ad)/a/(1+r*z)
    need(q.l>0 and C.h<0 and J.h<0)
    D=-C/J
    if free: need(D.l>-20*S)
    else: need(D.h<-20*S)
    label='free' if free else 'prescribed'
    for name,x in [('leading',q),('cubic',C),('slope',J),('shift',D),('second',eta*D*D),
                   ('gain1',gain(e1)),('gain2',gain(e2))]:
        show(label+' '+name,x)
