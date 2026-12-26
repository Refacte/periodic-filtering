'''Quartic seam-price and full displacement diagnostic for edition 93.
Run python -B quartic93.py with mpmath and tiecheck91.py. The calculation
uses the homogeneous terms, never any finite-budget crossing observations.
The latter module is used only for two unrestrained orbit samples at each
resolution. This floating-point computation is not an interval certificate.
'''
from mpmath import mp
from tiecheck91 import model as unconstrained

def check(p):
    if not p:
        raise ArithmeticError("quartic diagnostic failed")

def rates(L):
    r=mp.exp(-L)
    l=1/(2*(1+mp.sqrt(r)))
    A=mp.exp(-L*l)/(1-l+r*l)/L**2
    a=b=0
    S=[]
    for u in (l,l+mp.mpf('0.5')):
        E=mp.exp(-L*u)
        k=(1-r)*A-E/L
        inv=1/abs(k)
        a+=2*inv*u*(1-u)
        b+=2*inv*((1-u)**2+r*u**2)
        S.append((inv,u,1/k,E/(3*k*k),E/(2*k*k),L*E/(12*k**3)))
    z=-2*a/(b+mp.sqrt(b*b-4*r*a*a))
    return r,A,S,a,b,z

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
    def true(i):
        x=z**i
        y=beta*(x*x-x)
        return x,y,gamma*(x**3-x)-2*beta*y
    return r,A,z,sig,S,forms,gain,true,beta,gamma

def prices(L,K,free,cut,order=4):
    r,A,z,sig,S,forms,gain,true,beta,gamma=orbit_params(L)
    t,m=r**K,z**K
    pi=lambda k:r**k*(1-z**k)**2/(1-sig**k)**2
    chi=pi(1) if free else mp.mpf(1)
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
    def site(i):
        x,y,c=true(i)
        if i<0:
            h=sig**(-i)
            return x,y,h*(u-1),0,0,[(h*int(a==0),0) for a in use]
        n,j=divmod(i,K)
        v=theta[j]
        w=v+n*d
        j2=-(n*d*v+n*(n-1)*d*d/2)/A
        j3=(n*(n-1)*d*d*v/2+n*(n-1)*(n-2)*d**3/6)/A**2
        grad=[]
        for a in use:
            dv,dd=int(a==j),int(a==K)
            grad.append((dv+n*dd,-n*(d*dv+dd*(v+(n-1)*d))/A))
        return x,y,w-x,j2-y,j3-c,grad
    Q=C=D=0
    dq=mp.matrix(size,1)
    dc=mp.matrix(size,1)
    H=mp.matrix(size,size)
    V=site(-cut)
    for i in range(-cut,cut):
        W=site(i+1)
        for s in S:
            weight=r**i*s[0]
            (x,xt,xm),(y,yt,_),(h,ht,hm),(j,jt,_),(k,_,_)=(
                forms(v,s) for v in zip(V[:5],W[:5]))
            Q+=weight*h*h
            C+=weight*(2*h*j+h*h*(ht+xt)+2*h*x*ht)
            if order<4:
                continue
            D+=weight*(
                2*h*k+j*j+
                2*h*j*(ht+xt)+h*h*(jt+yt)+2*(j*x+h*y)*ht+2*h*x*jt+
                h*h*(hm+xm)**2+2*h*x*(hm*hm+2*hm*xm)+x*x*hm*hm+
                s[5]*h*h*(h*h+4*h*x+6*x*x))
            ds=[]
            for a in use:
                dh,dht,_=forms((V[5][a][0],W[5][a][0]),s)
                dj,_,_=forms((V[5][a][1],W[5][a][1]),s)
                ds.append(dh)
                dq[a]+=weight*2*h*dh
                dc[a]+=weight*(2*(dh*j+h*dj)+2*dh*(h*(ht+xt)+x*ht)
                                  +h*(h+2*x)*dht)
            for a in use:
                for b in use:
                    H[a,b]+=weight*2*ds[a]*ds[b]
        V=W
    x,y,c=true(-K)
    common2=Q*x*x/t
    common3=(C*x**3+2*Q*x*y)/t
    if order<4:
        return common2,common3
    check(mp.norm(dq)<mp.mpf('1e-29'))
    mp.cholesky(H)
    move=mp.fdot(dc,mp.lu_solve(H,dc))/2
    G=gain(u-1)
    check(move>0 and G>0)
    common4=((D-G-move)*x**4+3*C*x*x*y+Q*(y*y+2*x*c))/t
    return common2,common3,common4,D,G,move


def check_switch(L):
    # Test the quartic independently by differentiating a moving-root
    # primitive of the complete cell with an asymmetric displacement.
    r,A,z,sig,S,forms,gain,true,beta,gamma=orbit_params(L)
    v=mp.mpf('0.37'),mp.mpf('-1.25')
    def actual(eps):
        a,b=-A+eps*v[0],r*(-A+eps*v[1])
        def f(t):
            return a+(b-a)*t+mp.exp(-L*t)/L**2
        def F(t):
            return a*t+(b-a)*t*t/2-mp.exp(-L*t)/L**3
        u,w=[mp.findroot(f,s[1]) for s in S]
        return F(1)-F(0)-2*(F(w)-F(u))
    value=mp.diff(actual,mp.mpf(0),4)/24
    formula=0
    for s in S:
        l,_,m=forms(v,s)
        formula+=s[0]*(l*l*m*m+s[5]*l**4)
    check(abs(value-formula)<mp.mpf('1e-45'))

def run(prec,cut,site,step):
    mp.dps=prec
    h=mp.mpf(step)
    def zero(L):
        r,A,S,a,b,z=rates(L)
        return b-2*a
    L=mp.findroot(zero,(1,mp.mpf('1.3')))
    check_switch(L)
    def mu(lam):
        return -rates(lam)[5]
    def logamp(lam):
        # Only the unrestricted true orbit enters this computation.
        r,q,opt=unconstrained(lam)
        _,xs=opt(site+40,0,False,0)
        return mp.log(abs(xs[site-1]-q))-site*mp.log(mu(lam))
    eta=(mp.log(mu(L+h))-mp.log(mu(L-h)))/(2*h)
    slope=(logamp(L+h)-logamp(L-h))/(2*h)
    def out(label,*xs):
        print(label,*[mp.nstr(x,21) for x in xs],flush=True)
    print('digits',prec,'symmetric truncation',cut,'orbit site',site,'step',step,flush=True)
    out('lambda beta gamma',L,*orbit_params(L)[-2:])
    out('eta amplitude_log_slope',eta,slope)
    ans=[eta,orbit_params(L)[-1]]
    for free in [False,True]:
        mode='free' if free else 'prescribed'
        def gap(lam,n):
            a,b=[prices(lam,K,free,cut,n) for K in [1,2]]
            if n==4:
                out(mode+' K1 L M N raw gain move',*a)
                out(mode+' K2 L M N raw gain move',*b)
            return [v-u for u,v in zip(a,b)]
        l,m,f=gap(L,4)[:3]
        lp,mp_=gap(L+h,3)
        lm,mm=gap(L-h,3)
        J=(lp-lm)/(2*h)
        diff2=(lp+lm-2*l)/h**2
        diff3=(mp_-mm)/(2*h)
        shift=-m/J
        tau=slope*shift**2-(diff2*shift**2/2+diff3*shift+f)/J
        check(abs(l)<mp.mpf('1e-30') and m<0 and J<0)
        out(mode+' gap2_second gap3_prime gap4',diff2,diff3,f)
        out(mode+' shift eta_shift_squared tau',shift,eta*shift**2,tau)
        ans.extend((slope,shift,diff2,diff3,f,tau))
    return ans

if __name__=='__main__':
    a=run(85,106,104,'1e-15')
    b=run(110,138,134,'1e-19')
    check(max(abs(x-y) for x,y in zip(a,b))<mp.mpf('1e-20'))
    print('PASS two resolutions within 1e-20 on gamma, eta, log-slope, shifts, gap derivatives, quartic gaps and tau')
