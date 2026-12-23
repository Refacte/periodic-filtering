"""Strict noise effect on the integer grid. Python standard library only.
All bounds use exact fractions. Run python -B -S moderate85.py.
Input Q entries are Peano kernel heights divided by the slow initial density. The noisy witness has box [-D,0].
"""
from fractions import Fraction as F
from functools import lru_cache

eps=F(1,2**120)
def check(test):
    if not test: raise ArithmeticError('invalid certificate')

@lru_cache(None)
def E(x):
    # Dyadic approximation to exp(-x), absolute error below 2^-190.
    # 65! > 2^290. Each of seven squarings has amplification <=2.
    x=F(x)
    check(0<=x<=128)
    if not x:return F(1)
    y=x/128
    u=F(1)
    for j in range(64,0,-1):u=1-u*y/j
    T=2**220
    a=(u*T)//1
    check(0<=a<=T)
    for _ in range(7):a=(a*a)//T
    return F(a,T)

def gap(j,bank,Q,R):
    # Endpoint heights Q,R have error at most 6*2^-190 from the tail
    # formula below. With total gain <=1, 1e-6 <= l <= 12, errors in
    # K, K' and its primitive are each <=(30+4/l_min^2+4/l_min)*2^-190.
    def sample(t):
        v=Q+(R-Q)*t
        d=R-Q
        a=Q*t+(R-Q)*t*t/2
        for c,l in bank:
            x,y,z=E(j*l),E((j+1)*l),E((j+t)*l)
            v+=c*(z-(1-t)*x-t*y)/l
            d+=c*(x-y-l*z)/l
            a+=c*((x-z)/l-t*x+t*t*(x-y)/2)/l
        return v,d,a
    def upper(l,r,X,Y,depth):
        x,u,g=X;y,v,h=Y
        w=r-l
        # Nonpositive by the secant, or nonnegative by a tangent.
        if max(x,y)<=-eps:return g-h+2*eps
        if x>=eps and x+w*u>=2*eps:return h-g+2*eps
        if y>=eps and y-w*v>=2*eps:return h-g+2*eps
        if depth==0 or max(abs(x),abs(y))<=4*eps:
            return g-h+2*eps+w*(max(0,x+eps)+max(0,y+eps))
        m=(l+r)/2;Z=sample(m)
        return upper(l,m,X,Z,depth-1)+upper(m,r,Z,Y,depth-1)
    return upper(F(0),F(1),sample(F(0)),sample(F(1)),22)

def noiseless(bank,Q,q):
    # From n onward Q_j = c_slow * slow * exp(-j*slow) * q.
    # Split the continuing kernel into fast and slow geometric cells
    # and use the triangle inequality. Their slopes decay geometrically.
    n=len(Q)
    c,l=bank[1]
    check(0<=q<=1 and l<=1 and Q[0]==0)
    L=c*l*q*E(n*l);R=c*l*q*E((n+1)*l)
    u=sum(gap(j,bank,x,y) for j,(x,y) in enumerate(zip(Q,Q[1:]+[L])))
    for term,x,y in [(bank[0],F(0),F(0)),(bank[1],L,R)]:
        den=1-E(term[1])-eps
        check(den>0)
        u+=gap(n,[term],x,y)/den
    return u

def switches(z,u,y,v):
    # Curvatures +1,-1,+1 on the three pieces.
    mass=(1+u-v)/2
    check(0<mass<=1)
    a=(1+(y-z-(u+v)/2)/mass-mass)/2;b=a+mass
    check(0<=a<=b<=1 and u+1-2*(b-a)==v)
    check(z+u+F(1,2)-(1-a)**2+(1-b)**2==y)
    return a,b

def noisy(bank,D,states):
    check(states[-1]==states[-2])
    check(all(-D<=z<=0 and abs(u)<=1 for z,u in states))
    val=0
    for j,((z,u),(y,v)) in enumerate(zip(states,states[1:])):
        a,b=switches(z,u,y,v)
        for c,l in bank:
            # Two integrations by parts. All errors <=
            # (2+2/l+6/l^2)*2^-190 per unweighted cell.
            w=(z+u/l)*E(j*l)-(y+v/l)*E((j+1)*l)
            w+=(E(j*l)-E((j+1)*l)-2*E((j+a)*l)+2*E((j+b)*l))/(l*l)
            w-=eps
            if j==len(states)-2:
                check(1-E(l)>eps)
                w/=1-E(l)+(eps if w>=0 else -eps)
            val+=c*w
    return val

def show(x,up=False):
    t=10**18
    y=-((-x*t)//1) if up else x*t//1
    return f'{y//t}.{y%t:018d}'

def test(bank,Q,q,s,tail,bound):
    bank=[(F(c),F(l)) for c,l in bank]
    check(sum(c for c,l in bank)==1 and all(0<c and F(1,10**6)<=l<=12 for c,l in bank))
    s=F(s);q=F(q)
    D=s*s
    check(len(bank)==2 and 0<D<=1)
    states=[(F(0),F(1,2)),(F(0),-F(1,2)),(-D,F(1,2)-2*s)]+[(F(0),F(v)) for v in tail]
    u=noiseless(bank,[F(a)*bank[1][0]*bank[1][1] for a in Q],q)
    v=noisy(bank,D,states)
    check(v-u>bound)
    print('rates',*(l for c,l in bank),'D',D)
    print('R(0) upper',show(u,True),'R(D) lower',show(v),'gap lower',show(v-u))

if __name__=='__main__':
    test([(F(1,2),10),(F(1,2),F(1,10**6))],
         [0,18,-F(1,5),F(1,7),F(1,13)],F(3,32),F(1,32),
         [-F(1,8),F(1,24),0,0],F(6,10**10))
    test([(F(120000,120001),12),(F(1,120001),1)],
         [0,'.5336','-.00392','.00601','.00126','.000655','.0002'],F(88,1000),F(1,64),
         ['-.22','.04','-.11','-.035','-.07','-.06','-.06'],F(4,10**11))
    print('PASS two strict gaps')

