"""A rational ninth-order inverse enclosure with an independent determinant check."""
from fractions import Fraction as Q
from math import isqrt, ceil, comb, factorial
from phasepoly import P, B, C
from phaseorder import add, scale, grid, second, window
from phasefast import profile, _pi
from jet import mul, sub, coefficient, log_interval
from inverse import _exp

def chains(t,N,d):
    H=1<<d
    l=u=-H
    A=B=E=F=L=M=0
    for _ in range(N):
        L,M=((l+H)*L+3*A*E)//H,-((-((u+H)*M+3*B*F))//H)
        E,F=((l+H)*E+A*A)//H,-((-((u+H)*F+B*B))//H)
        A,B=H//2+(H+l)*A//H,H//2-(-(H+u)*B//H)
        l,u=l+l*l//(2*H),u-(-u*u//(2*H))
    assert -H<l<=u<0 and 0<A<=B and 0<E<=F and 0<L<=M
    pair=lambda i,j:(Q(i,H),Q(j,H))
    neg=pair(l,u),pair(A,B),pair(E,F),pair(L,M)
    k=(d-1).bit_length()
    top=2*_exp(t*(1<<k),d)
    y=int(H*top/(1+Q(8,H)))-2*H
    z=ceil(H*top)
    A,B,E,F,L,M=-H,0,-H,H,-2*H,2*H
    for _ in range(k+2+N):
        assert H<y<=z
        y,z=isqrt(H*(2*y-H)),1+isqrt(H*(2*z-H)-1)
        A,B=(A-H//2)*H//y,-((H//2-B)*H//z)
        assert A<=B<=0
        i,j=E*H-A*A,F*H-B*B
        E,F=min(i//y,i//z),max(-(-j//y),-(-j//z))
        lo,hi=mul((A,B),(E,F))
        i,j=L*H-3*hi,M*H-3*lo
        L,M=min(i//y,i//z),max(-(-j//y),-(-j//z))
        assert E<=F and L<=M
    assert H<y<=z and A<=B<0
    return neg,(pair(y-H,z-H),pair(A,B),pair(E,F),pair(L,M))

def endpoint(site,m,d):
    x,h,k,l=site
    N=32*m
    assert x[0]*x[1]>0 and Q(1,2*N)<=min(map(abs,x))<=max(map(abs,x))<=Q(5,N)
    inv=(1/x[1],1/x[0])
    ab=sorted(map(abs,x))
    lg=log_interval(ab[0],d)[0],log_interval(ab[1],d)[1]
    powers=[(1,1)]
    for _ in range(7):powers.append(mul(inv,powers[-1]))
    def layer(j,o=0):
        # o-th spatial derivative of the degree j coefficient of H+P.
        v=(0,0)
        for i in range(m-2*j,o-1,-1):
            c=P(i,j)*comb(i,o)*factorial(o)
            v=add(mul(v,x),(c,c))
        logd=lg if not o else scale((-1)**(o-1)*factorial(o-1),powers[o])
        v=add(v,scale(-2*B(j),logd))
        def term(i,c):
            return scale(c*(-1)**o*comb(i+o-1,o)*factorial(o),powers[i+o])
        for r in range(j+1):
            v=add(v,term(2*r+1,2*C(j-r)*(-1)**r/(2*r+1)))
            if r:v=add(v,term(2*r,B(j-r)*(-1)**r/r))
        return v
    hh=mul(h,h)
    return add(layer(3),mul(h,layer(2,1)),scale(Q(1,2),mul(k,layer(1,1))),
               scale(Q(1,2),mul(hh,layer(1,2))),scale(Q(1,6),mul(l,layer(0,1))),
               scale(Q(1,2),mul(mul(h,k),layer(0,2))),
               scale(Q(1,6),mul(mul(h,hh),layer(0,3))))

def third(t,m=40):
    if not __debug__:raise RuntimeError('enable assertions')
    assert isinstance(t,(int,Q)) and 1<=t<=2 and isinstance(m,int) and m>=24
    N=32*m
    d=4*m+96
    r=Q(1,m)
    y=r+r*r/2
    L=Q(4)
    for j in range(4):
        for i in range(1,m-2*j+1):
            L+=abs(P(i,j))*(2*y**i+sum(comb(i,h)*y**(i-h)/2**h for h in range(1,min(i,3)+1)))
    a=m+2
    L*=1+3*a*m*m+(Q(9,2)*a*a+27*a)*m**4+(Q(9,2)*a**3+81*a*a+486*a)*m**6
    tail=L*Q(12*m*m,N*8**(m-6))
    neg,pos=chains(Q(t),N,d)
    return grid(add(sub(endpoint(pos,m,d),endpoint(neg,m,d)),(-tail,tail)),1<<d)

def ninth(t,J):
    if not __debug__:raise RuntimeError('enable assertions')
    assert isinstance(t,(int,Q)) and 1<=t<=2 and isinstance(J,int) and J>=20
    n=J.bit_length()
    d=10*n+16
    p,q=_pi(d)
    m=3*n+18
    coeff=[add((J,J),profile(t,d)),coefficient(t,m,4*m+96),second(t,2*n+22),
           third(t,n+26),(Q(45,1000),Q(50,1000)),(0,0),(0,0)]
    l,u=Q(J),Q(J+3)
    for _ in range(4):
        v=(2*p/u)**2,(2*q/l)**2
        rhs=coeff[0]
        power=(1,1)
        for j in range(1,7):
            power=mul(power,v)
            rhs=add(rhs,mul(power,sub(coeff[j],scale(C(j),(l,u)))))
        a,b=grid(rhs,1<<d)
        l,u=max(l,a),min(u,b)
        assert l<=u
    return (2*p/u)**2,(2*q/l)**2

def independence():
    from itertools import permutations
    def row(t):
        l,u=log_interval(Q(2),268)
        return [add(profile(t,160),mul(log_interval(t,268),(1/u,1/l))),
                coefficient(t,58,340),second(t,64),third(t,66)]
    x=row(Q(1))
    rows=[[sub(a,b) for a,b in zip(row(t),x)] for t in [Q(9,8),Q(5,4),Q(3,2),Q(7,4),Q(15,8)]]
    for w in rows:w.append(mul(w[1],w[1]))
    for size in (4,5):
        y=(0,0)
        for perm in permutations(range(size)):
            w=(1,1)
            for i,j in enumerate(perm):
                w=mul(w,rows[i][j])
                if sum(k>j for k in perm[:i])%2:w=scale(-1,w)
            y=add(y,w)
        print('determinant',size,*map(float,y),flush=True)
        if size==5:assert Q('-2.472e-67')<y[0]<=y[1]<Q('-2.471e-67')
        if size==4:assert Q('-2.050e-47')<y[0]<=y[1]<Q('-2.049e-47')

if __name__=='__main__':
    from inverse import inverse
    independence()
    for t in [Q(1),Q(4,3),Q(3,2),Q(2)]:
        print(t,*map(float,third(t)))
        for j in [20,21,32,63,64,255,1024]:
            l,u,e=inverse(t,j,128,'plain')
            a,b=ninth(t,j)
            assert e==0 and 0<a<=l<=u<=b
    bounds=['9.87e-8','7.11e-14','8.12e-32','8.13e-50','8.13e-86','8.13e-176']
    for j,upper in zip([20,100,10**4,10**6,10**10,10**20],bounds):
        l,u=ninth(1,j)
        a,b=window(1,j)
        print(j,'seventh and ninth',float(b/a-1),float(u/l-1))
        assert 0<a<=l<u<=b and u/l-1<Q(upper)
    print('PASS rational independence and 28 direct enclosures, six nested tests')
