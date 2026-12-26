'''Independent orbit coefficient and sharp cost enclosures, using integer intervals.
Run python -B -S modes94.py. Coefficients use X = q + A x,
x(t) = t + ... . No quartic price code is used.'''
from finite93 import R,I,S,pos,lt,need,expneg,mag,threshold
from amplitude93 import sqrt
def series(L,d):
    s=expneg(L/2);r=s*s
    u=1/(2*(1+s));v=u+R(1,2)
    A=expneg(L*u)/((1-u+r*u)*L**2)
    a=b=0
    for t,o in ((u,-1),(v,1)):
        w=2*o/(A*((1-r)-L*(1-t+r*t)))
        a+=w*t*(1-t);b+=w*((1-t)**2+r*t*t)
    z=-2*a/(b+sqrt(b*b-4*r*a*a))
    x=[0,1]
    U=[u];V=[v]
    EU=[1];EV=[1]
    def switch(Q,E,n,p):
        t=Q[0]
        g=1-t+r*t
        H=-L*sum(j*Q[j]*E[n-j] for j in range(1,n))/n
        W=sum(Q[j]*(r*z**(n-j)-1)*x[n-j] for j in range(1,n))
        h=-(g*H+W+p*(1-t+r*t*z**n))/(1-r-L*g)
        return h,H-L*h
    for n in range(1,d+1):
        c=sum(V[j]*V[n-j]-U[j]*U[n-j] for j in range(1,n))
        def row(p):
            du,_=switch(U,EU,n,p);dv,_=switch(V,EV,n,p)
            return (1-z**n)*(2*(v*dv-u*du)+c)+2*z**n*(dv-du)
        if n>1:
            # Affine derivative at order n. Compute directly to avoid dependency.
            def dx(t):return -(1-t+r*t*z**n)/(1-r-L*(1-t+r*t))
            deriv=2*((1-z**n)*(v*dx(v)-u*dx(u))+z**n*(dx(v)-dx(u)))
            x.append(-row(0)/deriv)
        du,eu=switch(U,EU,n,x[n]);dv,ev=switch(V,EV,n,x[n])
        err=row(x[n])
        need(err.l<=0<=err.h,'row',n)
        U.append(du);V.append(dv);EU.append(eu);EV.append(ev)
    return x,A,z,s,a

def show(key,v):
    unit=10**12
    k=v.l*unit//S
    need(k*S<v.l*unit and v.h*unit<(k+1)*S,'width',key)
    print(key, k,'< value times 10^12 <', k+1)
def main():
    n=1147479794811413773671267222328878208852
    L=I(R(n,10**39).l,R(n+1,10**39).h)
    pos(threshold(I(L.l)));pos(-threshold(I(L.h)))
    x,A,z,s,a=series(L,12)
    xi=-s*z
    U=s*a/(2*xi)
    for d in range(1,13):
        gamma=R(1) if d==1 else x[d]/A**(d-1)
        pos((-1)**(d-1)*gamma)
        h=s*z**d
        base=U*gamma**2*(1+xi*h)**2/(1-h*h)
        factors=[((h-s*z**j)/(1-h*s*z**j))**2 for j in range(d)]
        fixed=base
        for f in factors:
            pos(f);lt(f,1)
            fixed*=f
        free=fixed
        for f in factors:free*=f
        pos(free);lt(free,fixed)
        if d<=4:
            if d>=2:show('gamma'+str(d),gamma)
            show('fixed'+str(d),fixed);show('free'+str(d),free)
        if d==2:
            show('move root 0 only',fixed*factors[0])
            show('move root 1 only',fixed*factors[1])
            lt(factors[0],factors[1])
    print('PASS independent switch recurrence and strict products through degree 12')
if __name__=='__main__':main()
