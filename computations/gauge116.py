"""Wiener proof for the analytic part of the stationary gauge. Run in edition root."""
from flint import arb as B,arb_poly as P,arb_series as S,ctx, acb as Z
import signs104 as s
from signs104 import T,norm,fix,need
def source():
    ctx.prec=1100
    s.N=880
    s.scale=B(201)/200
    p,R=s.root()
    c=s.critical()+B(0,B(2)**-250)
    x,a,k=s.trial(R,s.N)
    x,a,k=s.mid(s.even(x)),s.mid(s.odd(a)),s.mid(s.even(k))
    m=s.mult(x,a,k)
    y=s.mid(s.even(s.shift(m.log(),2)))
    ctx.cap=s.N
    u=s.u=T(P([0,0,s.scale**2]))
    z=u*(2-u)*R
    for model,par in [(x,0),(a,1),(k,0),(y,0)]:
        need(all(j%2==par or v==0 for j,v in enumerate(model.coeffs()[:s.N])))
    X,l=s.solvez(c,p,z,s.zmodel(x))
    A,K=s.solvec(X,c,s.zmodel(a),s.zmodel(k))
    beta=s.solvemy(X,A,K,l,s.zmodel(y))
    return R,X,beta,l

def cubic(a,z):
    # z = -sqrt(1-eps). The unscaled center variable is normalized by T1=1.
    e=a.exp();r=(-4*a).exp()
    c=1-2/(1+e**2);g=(e+1/e)/2;b=(e-1/e)/2
    D=a*g-b
    def rows(x):
        return (2+c+x*(2-c),x-1,(1-r*x)*(a*b+(2+c)*D)-4*D,
                (1-r*x)*(a*g+(2+c)*a*b-b)-4*a*b)
    def det(x):
        p,q,u,v=rows(x)
        return p*v-q*u
    def rhs(n,x):
        pair=[a*sum(i*(C[i]+sign*A[i])*L[n-i] for i in range(1,n))/n
              for sign,L in zip((1,-1),E)]
        f=(pair[0]-pair[1])/2-sum(A[i]*F[n-i] for i in range(1,n))
        d=(x-1)*sum(A[i]*C[n-i] for i in range(1,n))
        h=(1-r*x)*((pair[0]+pair[1])/2+(2+c)*f-sum(C[i]*F[n-i] for i in range(1,n)))-4*f
        return pair,f,d,h
    A=[0,(1-z)/rows(z)[0]]
    C=[0,1]
    E=[[w,a*(1+sign*A[1])*w] for sign,w in [(1,e),(-1,1/e)]]
    F=[b,(E[0][1]-E[1][1])/2-A[1]*b]
    p,q,u,v=rows(z**2)
    pair,f,d,h=rhs(2,z**2)
    A.append((q*h-v*d)/(p*v-q*u))
    C.append((u*d-p*h)/(p*v-q*u))
    for sign,L,t in zip((1,-1),E,pair):L.append(t+a*(C[2]+sign*A[2])*L[0])
    F.append((E[0][2]-E[1][2])/2-A[1]*F[1]-A[2]*b)
    z3=z*z*z
    p,q,u,v=rows(z3)
    pair,f,d,h=rhs(3,z3)
    d1=(det(1)-det(-1))/2
    d2=(det(1)+det(-1))/2-det(0)
    return (u*d-p*h)/(-z*(d1+d2*(z+z3)))
def log_w(v):
    need(v.p[0]>v.e)
    q=fix(P(S(v.p).log().coeffs()))
    # certificate for the logarithm by a derivative residual and Neumann inverse
    f=v.inv()
    need(v.e*f.bound()<B('.01'))
    e=norm(v.p*q.derivative()-v.p.derivative())+v.e
    cost=2*f.bound()*e+abs(q[0]-v.p[0].log())
    return T(q,cost)
def gauge():
    R,x,b,l=source()
    t=cubic(x,-(l/2).exp())
    he=l.cut(2)/((2-s.u)*R)
    Q=(log_w(b*2)-log_w(t))/2+(b-B(1)/2)*log_w(he)
    need(Q.bound()<2 and Q.e<B('2e-23'))
    print('T3',t.p[0].str(12),t.bound().str(10),t.e.str(5))
    print('norm',Q.bound().str(8),'budget',Q.e.str(9))
    return R,Q

def verify(R,Q,output=False):
    from math import comb,factorial
    eta=s.scale**2
    row=[Q.p[2*i]/eta**i for i in range(s.N//2)]
    need(all(v==0 for j,v in enumerate(Q.p.coeffs()) if j%2))
    # Error for sum |j falling p| times the coefficient errors at radius one.
    err=lambda p: Q.e*factorial(p)*(eta/(eta-1))**p
    need(err(1)<B('1e-19') and err(3)<B('2e-16'))
    E1,E3=B(0,err(1)),B(0,err(3))
    dlim=sum(j*y for j,y in enumerate(row))+E1
    el=sum(j*(j-1)*(j-2)*y for j,y in enumerate(row))+E3
    K=dlim/(2*B.pi().sqrt())
    print('gauge leading amplitude',K.str(13),'third derivative at 1',el.str(10))
    need(B('.15443108731')<K<B('.15443108733') and B('.54')<dlim<B('.548'))
    def weight(n,values):
        v=B(0); q=B(1)
        for j in range(1,min(len(values),n+1)):
            v+=q*values[j]
            if j<n:q*=B(2*(n-j))/(2*n-j-1)
        return v
    d=[i*v for i,v in enumerate(row)]
    e=[i*(i+1)*(i+2)*v for i,v in enumerate(row[2:])]
    # Monotonicity of normalized coefficients. Tail minorant uses q_(999,j)
    # for positive terms and 1 for negative terms.
    need(weight(999,[v.max(0) for v in e])+sum(v.min(0) for v in e)+E3>6)
    need(sum(abs(v) for v in e)+err(3)<290)
    arow=[B(0)]
    for n in range(1,1001):
        y=weight(n,d)+E1
        arow.append(y)
        need(-1<y<0 if n in (1,3) else 0<y<B('.548'),n)
        if n>=3:
            z=weight(n-2,e)+E3
            need((z-((2*n-5)*(2*n-3))*(y-arow[n-1])).contains(0))
            need(z<0 if n==3 else z>0)
        if n>=5:
            need((2*n-3)*B(n).sqrt()*y>2*(n-1)*B(n-1).sqrt()*arow[n-1],n)
    print('PASS exceptions 1,3, positive from 4, increasing square-root normalization')
    # For n >= 1001, d[n]-d[n-1] > 6/(4 n^2), d<.548 by monotone convergence.
    # The n^(3/2)-normalized Catalan loss is less than 1/n^2.
    b=B('4503063780.4878928094','1e-8')
    A=2*B.pi()**2
    Rg=B('.202895118378028313')
    def cn(n):return B(comb(2*n,n))/((2*n-1)*4**n)
    # Compare the positive orders of the independent epsilon chart.
    import json
    from pathlib import Path
    dchart=json.loads(Path('chart115.json').read_text())[0]
    ctx.cap=12
    he,be,ell=(S([B(s) for s in dchart[i]]) for i in (1,3,4))
    old=(ell/ell[0]).log()+be*he.log()
    need(old.prec>=12)
    for n in range(1,12):
        diff=old[n]*(-B(2)**24*R)**n-arow[n]*cn(n)
        need(diff.contains(0) and abs(diff)<B('1e-18'), n)
    print('PASS original normalization, 11 independent low-order overlaps')
    vals=[]
    for n in range(229,321):
        a=n-4
        q=arow[n]*cn(n)
        mult=A**(n-1)/(R**n*factorial(a)*b*226*227)
        v=mult*q
        g=mult*B('.0485')*(R/Rg)**n/(n*B(n).sqrt())
        if n in [229,230,231,233,250,300]:
            print('index',n,'C_n',(q*n*B(n).sqrt()).str(12),'gauge',v.str(11),'model',g.str(11))
        vals.append((a,v,g))
    # For n>=321, 0<q_n*R^n<.155/n^(3/2). The model has the same upper
    # bound with .0485 and a strictly smaller radius. Use .204 for the sum.
    n=321
    t=A**(n-1)*B('.204')/(Rg**n*factorial(n-4)*b*226*227*n*B(n).sqrt())
    need(t<B('1e-36') and A/(Rg*(n-4))<B(1)/3)
    for diff,targets in [(0,['154.19435401','203.84786744']),(1,['34728.183987','45911.316582'])]:
        for rho,target in enumerate(targets):
            rate=2*(317**diff*t)**2
            out=(sum((a**diff*(v+rho*g))**2 for a,v,g in vals)+B(0,rate)).sqrt()
            print('derivative degree',diff,'plus geometric',rho,'norm',out.str(12))
            need(abs(out-B(target))<B('1e-5'))
    need(B('139.408447')<vals[0][1]<B('139.408448'))
    need(B('59.627509')<vals[1][1]<B('59.627510'))
    need(B('.15060864')<arow[229]*cn(229)*229*B(229).sqrt()<B('.15060865'))
    # Enclose a whole grid of projected analytic-gauge samples. N>316, so
    # all retained polynomial values can be recovered without wraparound.
    N=2048
    r=1-B(2)**-15
    c=[B(0)]*N
    for a,v,g in vals:c[a]=v*r**a
    z=Z(B(0,2*t),B(0,2*t))
    samples=[N*val+z for val in Z.dft(c,inverse=True)]
    obs=Z.dft(samples)
    need(all(abs(obs[i]/N-c[i])<B('1e-11') for i in range(N)))
    need(all(max(v.real.rad(),v.imag.rad())<B('1e-12') for v in samples))
    print('PASS 2048 interior analytic-gauge samples including infinite tail')
    for i in [0,512,1024]:
        print('gauge sample',i,samples[i].str(12))
    # Include the geometric term on the tuned grid.
    radius=(B(41)/1000).root(N)
    c=[B(0)]*N
    for a,v,g in vals:c[a]=(v+g)*radius**a
    full=[N*val+z for val in Z.dft(c,inverse=True)]
    need(all(max(v.real.rad(),v.imag.rad())<B('1e-12') for v in full))
    print('PASS tuned comparison grid of gauge plus geometric term at r^2048=.041')
    if output:
        import json
        from pathlib import Path
        def pack(v):return [v.real.str(55),v.imag.str(55)]
        Path(output).write_text(json.dumps(dict(outer=[pack(v) for v in samples],tuned=[pack(v) for v in full])))
    print('PASS projected gauge only. Physical stationary time remains unknown.')
    return vals
if __name__=='__main__':
    import sys
    verify(*gauge(),*sys.argv[1:])
