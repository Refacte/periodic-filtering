'''Directed integer certificate for the two tied leading prices.
Run python -B -S tie91.py beside low88.py. No floating-point tests.
'''
from low88 import R,I,T,span,expneg,pos,lt,inside,maxabs,check
def expm(z): return expneg(z/2)**2
def root(h):
    s=expm(h)
    return (1-s*s)*(s*s+4*s-1)-h*s*(s*s+3)

lo,hi=R(573739897405706886,10**18),R(573739897405706887,10**18)
pos(root(lo))
lt(root(hi),0)
h=span(lo,hi)
lam=2*h
s=expm(h)
r=s*s
lt(r,R(1,3))
l=1/(2*(1+s))
A=expm(lam*l)/((1-l+r*l)*lam**2)
pos(A-R(1,2))
mu=1/(1+(1-r).sqrt()) # smaller solution of 1+r*mu^2=2*mu
inside(mu,R(1,2),R(3,5))
z=-mu
iz=-(1/mu)
sw=[]
for t,sgn in [(l,-1),(l+R(1,2),1)]:
    E=expm(lam*t)
    k=(1-r)*A-E/lam
    w=sgn*k
    pos(w-R(1,20))
    sw.append((t,E,sgn,1/w))
a=sum(2*t*(1-t)*inv for t,_,_,inv in sw)
b=2*a

def qform(x,y):
    return sum(inv*((1-t)*x+r*t*y)**2 for t,_,_,inv in sw)
def dq(x,y,u,v):
    return sum(2*inv*((1-t)*x+r*t*y)*((1-t)*u+r*t*v)
               for t,_,_,inv in sw)
def dc(x,y,u,v):
    ans=R(0)
    for t,E,sgn,inv in sw:
        d=(1-t)*x+r*t*y
        e=(1-t)*u+r*t*v
        ans+=inv**2*(-sgn*(2*d*e*(r*y-x)+d*d*(r*v-u))+inv*E*d*d*e)
    return ans
def cubic(x,y):return dc(x,y,x,y)/3
beta=-(dc(iz,1,0,1)/r+dc(1,z,1,0))/(a*iz**2+b+r*a*z**2)
lt(maxabs(beta),100)

def pi2(K):
    t,m=r**K,z**K
    return t*(1-m)**2/(1-t*m)**2

def price(K,free):
    t,m=r**K,z**K
    chi=pi2(1) if free else R(1)
    u=1-pi2(K)*chi
    d=(chi-1)*(1-t)*(1-m)/(1-t*m)
    seeds=[u]
    if K==2:
        dual=mu**2+1/r
        B0=z*(1-m)*(u+chi-1)/dual-(1+mu)*d*t/(1-t)
        seeds.append(B0+z*u)
    for w in seeds+[d]:lt(maxabs(w),2)
    def site(i):
        n,j=divmod(i,K)
        w=seeds[j]+n*d
        c=-(n*d*seeds[j]+(n*(n-1)//2)*d*d)/A
        x=z**i
        return w-x,c-beta*(x*x-x),x
    e=u-1
    f=r*z*e
    Q=qform(f,e)/r/(1-r*z**2)
    C=cubic(f,e)/r/(1-r**2*z**3)+dc(f,e,iz,1)/r/(1-r*z)
    for i in range(100):
        x,u1,p=site(i)
        y,v1,q=site(i+1)
        Q+=r**i*qform(x,y)
        C+=r**i*(dq(x,y,u1,v1)+cubic(x,y)+dc(x,y,p,q))
    check(2*10**9*102**3*10**24 < 3**100)
    Q+=I(-1,1)
    C+=I(-1,1)
    omega=a/(2*mu)*(1-r*mu**2)
    check((Q-omega*pi2(K)*chi).a<=0<=(Q-omega*pi2(K)*chi).b)
    return Q/(t*m**2), (C+2*beta*Q*(1-m))*iz**(3*K)/t

# Derivative of b/a - 2 at the crossing, in the full rate variable.
# (b/a-2) = (1-s)*root(h) / den.
den=(1+2*s)*(1-s-h*s)+s*(2+s)*(h-1+s)
dh=2*r*(r+4*s-1)-(1-r)*(2*r+4*s)-s*(r+3)+h*s*(3*r+3)
slope=(1-s)*dh/(2*den)
lt(slope,0)
for free in (False,True):
    q1,c1=price(1,free)
    q2,c2=price(2,free)
    check((q1-q2).a<=0<=(q1-q2).b)
    pos(q1)
    C=c2-c1
    deriv=2*q1*slope/(1-r*mu)
    shift=C/(-deriv)
    lower=-409550873 if free else -1312667535
    inside(C,R(lower,10**6),R(lower+1,10**6))
    print('PASS', 'free' if free else 'prescribed',lower,'< 10^6 * cubic difference <',lower+1)
    bound=-14979340 if free else -26491205
    inside(shift,R(bound,10**6),R(bound+1,10**6))
    print('PASS',bound,'< 10^6 * boundary shift <',bound+1)
