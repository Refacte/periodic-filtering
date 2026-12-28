"""Enclosed jets of two endpoint amplitudes. Run from the edition directory."""
from flint import acb as Z,arb as R,acb_series as S,ctx
from prefix114 import initial,require
from harmonic114 import m,compose,root,logeq
from fold105 import calc
from pathlib import Path
import json,sys
N,H,P,L,K=5000,68,10,199,10
def generate():
    data,out=initial(K+1,L,R(2)**-24)
    def serial(s):
        require(s.prec>=K+2)
        return [s[i].str(310) for i in range(K+2)]
    return json.dumps([[serial(q) for q in data],[[serial(q) for q in row] for row in out]])
def read(raw):
    ctx.prec=950
    ctx.cap=K+2
    def series(v):return S([R(s) for s in v])
    d,f=json.loads(raw)
    a,he,si,b,ell,y=map(series,d)
    r=R(2)**-24
    t=1-1/he
    adj=S([t[j+1]/r for j in range(K+1)],prec=K+1)
    ctx.cap=K+1
    def cut(q):return S([q[j] for j in range(K+1)])
    out=[[cut(series(q)) for q in row] for row in f]
    return cut(a),cut(he),cut(si),cut(y),adj,out

def size(z):
    require(z.prec>=K+1)
    return sum((abs(z[j]) for j in range(K+1)),R(0)).upper()
def checktail(z,h,si,out):
    u=root(z[0],h,si)
    for _ in range(6):
        u=m(u-(logeq(u,h,si)-z)*(1+h*u)/(1-si/u))
    require(size(logeq(u,h,si)-z)<R('1e-247'),'root')
    require(u[0].imag<-56 and 4500<abs(u[0])<5500 and size(u-u[0])<10)
    bump=R(0,'1e-240')
    u=S([u[j]+Z(bump,bump) for j in range(K+1)])
    s=1/u.sqrt()
    def val(f):
        y=S([])
        for c in f[::-1]:y=y*s+c
        return y
    return tuple(val(f) for f in out)
def observation(raw,j):
    a,he,si,y0,adj,out=read(raw)
    h=S([0,R(2)**-24])*he
    c=1-2/(1+(2*a).exp()); r=(-4*a).exp()
    y=Z(2*R(j)/P,-H); z=S([y])
    inp=checktail(z+N,h,si,out)
    A,T=map(m,inp)
    require(all(size(x-t)<R('1e-220') for x,t in zip(inp,(A,T))),'seed')
    f0=[[w[0] for w in row[:61]] for row in out]
    from slope114 import critical
    def branch(i,A,T):
        s=(-1)**i*critical(y+i,si[0])
        for x,row in zip((A,T),f0):
            v=Z(0)
            for t in row[::-1]:v=v*s+t
            require(abs(x[0]-v)<R('1e-11'),'branch',i)
    branch(N,A,T)
    for k in range(N-1,-N-1,-1):
        G=(2-c)*A+(1+A)*T
        F=r*calc(1+A,T,a,c,2)[0]
        T=-T
        for _ in range(10):
            v=2+c-T;w=(2+c-G)/v
            f,fw,ft,_,_=calc(w,T,a,c,-2)
            step=m((f-F)/(ft+fw*w/v))
            T=m(T-step)
            if size(step)<R('1e-116'):break
        A=m((2+c-G)/(2+c-T)-1)
        f=calc(1+A,T,a,c,-2)[0]
        require(max(size((2+c)*A-(1+A)*T+G),size(f-F))<R('1e-220'),'step',k)
        branch(k,A,T)
    s=m(1/root(y-N,h,si).sqrt())
    for _ in range(7):
        t,d=compose(out[1],s)
        s=m(s-(t-T)/d)
    disp=m(logeq(1/(s*s),h,si)-(z-N))
    require(size(disp)<R('1e-90'),'disp')
    joined=checktail(z-N+disp,h,si,out)
    require(max(size(x-t) for x,t in zip(joined,(A,T)))<R('1e-215'),'join')
    return [[w.str(260) for w in (disp[i].real,disp[i].imag)] for i in range(K+1)]

def charttests(raw,detail=False):
    a,he,si,y,adj,out=read(raw)
    r=R(2)**-24
    require(size(a-a[0].mid())<2*r and size(si)<2 and size(si-si[0].mid())<2*r and size(he)<R('1.001'))
    c=1-2/(1+(2*a).exp())
    require(size(c-c[0].mid())<2*r)
    require(size(y)<2)
    for row in out:
        def poly(t,f):
            t=R(t)
            return (sum(f(i,x)*t**i for i,x in enumerate(row))).upper()
        t=lambda i,x:size(x)
        d=lambda i,x:size(x-(x[0].mid() if i<=60 else 0))
        vals=(poly('.23',t),poly('.15',t),poly('.15',lambda i,x:i*t(i,x))/R('.15'),
              poly('.15',d),poly('.15',lambda i,x:i*d(i,x))/R('.15'))
        if detail:print([v.str(8) for v in vals])
        require(all(x<R(b) for x,b in zip(vals,['1','.6','5','1e-7','1e-6'])))
    print('PASS scaled chart sums, shifts of parameters, comparison with degree 60',flush=True)
def combine(raw,results):
    a,he,si,y,adj,out=read(raw)
    pi=R.pi();i=Z(0,1);r=R(2)**-24
    total=S([])
    require(len(results)==P)
    for j,res in enumerate(results):
        require(len(res)==K+1)
        v=S([Z(R(x),R(t)) for x,t in res])
        require(size(v)<R('1e-90'))
        total+=v*(2*pi*i*j/P).exp()
    total=total*(pi*H).exp()/P
    print('PASS',P,'observations of',2*N,'equations. Join and rounding checked.')
    err=Z(R(0,'1e-11'),R(0,'1e-11'))
    cm=S([total[j]+err*r**j for j in range(K+1)])
    cp=S([cm[j].conjugate() for j in range(K+1)])
    y=S([y[j]+R(0,'1e-95') for j in range(K+1)])
    A=2*pi**2
    left=he*(A*(si-adj)).exp()*cp*((pi*i*y).exp()+pi*i*cm)/2
    right=-he*(A*adj).exp()*cm*(-pi*i*y).exp()/2
    ls=[left[j].imag/r**j for j in range(K+1)]
    rs=[right[j].imag/r**j for j in range(K+1)]
    for j,(l,u) in enumerate(zip(ls,rs)):
        print('J',j,l.str(10),u.str(10))
    fixed=[line.split() for line in Path('diag114-34.txt').read_text().splitlines() if line.startswith('amplitudes ')]
    for n in (229,230):
        for j in range(11):
            z=-(-1)**j*ls[j]-(-1)**n*rs[j]
            expected=-(-1)**j*R(fixed[j][2])-(-1)**n*R(fixed[j][3])
            require(abs(z/expected-1)<R('1e-7'))
            if j in (1,2):
                beta=R('4503063780.489', '.004')
                normalized=z*A**j/(beta*pi)
                low,high=[None,(577,578),(206000,206100)][j]
                require(low<normalized<high,normalized)
    print('PASS both parities through degree ten, relative 1e-7 and derivative envelopes')
    for n in (229,230,231,233):
        F=R(0)
        from math import factorial
        def h(n,j):return -(-1)**j*ls[j]-(-1)**n*rs[j]
        for j in range(K+1):
            require(h(n,j)>0 and (229-j)*R('.202895118378028313')*h(n+1,j)>2*A*h(n,j))
            F+=factorial(n-2-j)*h(n,j)/(pi*A**(n-1-j))
            if j in (7,10):
                g=R('.0485')/R('.202895118378028313')**n/(n*R(n).sqrt())
                print('ratio',n,j+1,(F/g).str(10))
                print('margin',n,j+1,((F-g)*A**(n-1)/factorial(n-2)).str(9))
    print('PASS positive terms and doubling relative to the geometric comparison')
def project(raw):
    import concurrent.futures as cf
    from itertools import repeat
    with cf.ProcessPoolExecutor(max_workers=P) as pool:
        return list(pool.map(observation,repeat(raw),range(P)))
def main():
    raw=generate()
    charttests(raw)
    combine(raw,project(raw))
if __name__=='__main__':main()
