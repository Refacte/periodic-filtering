'''Direct high-precision numerical diagnostic at the stride threshold.
Requires mpmath. Run python -B tiecheck91.py. This solves stationarity
for the original, truncated absolute-integral objectives. It is a test of
sign and normalization, not a global optimality or interval certificate.
'''
from mpmath import mp

def check(condition):
    if not condition: raise ArithmeticError('diagnostic failed')

def model(lam):
    r=mp.exp(-lam)
    s=mp.sqrt(r)
    c=1/(lam*lam)
    l=1/(2*(1+s))
    q=c*(1-mp.exp(-lam*l)/(1-l+r*l))
    def cell(x,y):
        # Local kernel A + B*t + c*exp(-lam*t). F is its primitive.
        A=x-c
        B=r*(y-c)-A
        def switch(t):
            for _ in range(24):
                e=c*mp.exp(-lam*t)
                d=B-lam*e
                dt=(A+B*t+e)/d
                if abs(dt)<32*mp.eps: return t,2/abs(d)
                t-=dt
            raise ArithmeticError('failed switch')
        u,w=switch(mp.mpf(0))
        v,z=switch(mp.mpf(1))
        check(0<=u<v<=1)
        def F(t):
            return t*(A+B*t/2)-c/lam*mp.expm1(-lam*t)
        cost=F(1)-2*(F(v)-F(u))
        L=mp.mpf('.5')-(v-u)*(2-v-u)
        R=r*(mp.mpf('.5')-(v-u)*(u+v))
        X=w*(1-u)**2+z*(1-v)**2
        Y=r*(w*u*(1-u)+z*v*(1-v))
        Z=r*r*(w*u*u+z*v*v)
        return cost,L,R,X,Y,Z

    def optimize(N,K,free,tail,seed=None):
        # K=0 uses the unconstrained finite section, terminal value q.
        # Otherwise unknown sites 1,...,N-1 followed optionally by v.
        B=N-K
        sites=N-1
        size=sites+int(free)
        x=[q]*sites if seed is None else seed[:sites]
        if free:x.append(mp.mpf(1))
        for step in range(12):
            v=x[-1] if free else mp.mpf(1)
            def coord(i):
                if i==0:return mp.mpf(0),{},{}
                if i<N:return x[i-1],{i-1:1},{}
                if K==0:return q,{},{}
                m,t=divmod(i-B,K)
                j=B+t-1
                d={j:v**m}
                D={}
                if free:
                    a=m*v**(m-1)
                    d[sites]=a*(x[j]-c)
                    D[j,sites]=D[sites,j]=a
                    D[sites,sites]=a*(m-1)*(x[j]-c)/v
                return c+(x[j]-c)*v**m,d,D

            U=[[mp.mpf(0)]*size for _ in x]
            g=[mp.mpf(0)]*size
            def grad(d,D,a):
                for j,t in d.items():g[j]+=a*t
                for (j,k),t in D.items():U[j][k]+=a*t
            def hess(d,e,a):
                for j,t in d.items():
                    for k,u in e.items():U[j][k]+=a*t*u
            total=mp.mpf(0)
            p=lam
            a,d,D=coord(0)
            for i in range(N+tail):
                b,e,E=coord(i+1)
                w,L,R,X,Y,Z=cell(a,b)
                total+=p*w
                grad(d,D,p*L)
                grad(e,E,p*R)
                hess(d,d,p*X)
                hess(d,e,p*Y)
                hess(e,d,p*Y)
                hess(e,e,p*Z)
                a,d,D=b,e,E
                p*=r
            # Positive-pivot elimination, retaining the border for free v.
            for i in range(size):
                check(U[i][i]>0)
                for j in range(i+1,size):
                    if not U[j][i]: continue
                    z=U[j][i]/U[i][i]
                    for k in range(i+1,size):U[j][k]-=z*U[i][k]
                    g[j]-=z*g[i]
            for i in reversed(range(size)):
                g[i]=(g[i]-sum(U[i][j]*g[j] for j in range(i+1,size)))/U[i][i]
            if max(map(abs,g))<mp.sqrt(mp.eps):
                if K:check(0<v*r**K<1)
                return total,x
            x=[a-b for a,b in zip(x,g)]
        raise ArithmeticError('failed optimization')
    return r,q,optimize

def run(dps,tail,Ns):
    mp.dps=dps
    def f(lam):
        r,q,_=model(lam)
        l=1/(2*(1+mp.sqrt(r)))
        a=b=0
        for t in (l,l+mp.mpf('.5')):
            w=2/abs((1-r)*(1/(lam*lam)-q)-mp.exp(-lam*t)/lam)
            a+=w*t*(1-t)
            b+=w*((1-t)**2+r*t*t)
        return b-2*a
    lam=mp.findroot(f,(1,1.3))
    r,q,optimize=model(lam)
    _,seed=optimize(max(Ns)+tail//2,0,False,0)
    print('digits',dps,'tail',tail,'lambda',mp.nstr(lam,30))
    print('N | y_N | (H_2 - H_1)/(p_N y_N^3), prescribed then free',flush=True)
    for N in Ns:
        y=seed[N-1]-q
        row=[N,mp.nstr(y,8)]
        for mode in (False,True):
            h1,h2=[optimize(N,K,mode,tail,seed)[0] for K in (1,2)]
            row.append(mp.nstr((h2-h1)/(lam*r**N*y**3),16))
        print(*row,flush=True)

if __name__=='__main__':
    run(65,92,[16,17,24,25])
    run(88,133,[24,25,36,37,44,45])
