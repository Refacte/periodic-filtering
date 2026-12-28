"""Two-stage finite enclosure of early stationary coefficients. Run in edition root."""
from flint import arb as B,arb_series as S,ctx
from pathlib import Path
import prefix114 as p
import json,sys
from prefix114 import require,norm,vn,mnorm,mid,mmid,mv,mm,inv
from fold105 import calc
p.calc=calc
N,K,L,r=2450,62,269,B(2)**-16
def generate():
    ns=vars(p).copy()
    text=Path("prefix114.py").read_text()
    exec(text[text.index("def chart("):text.index("def mnorm(")].replace("roots(580)","roots(790)"),ns)
    data,rows=ns["initial"](K,L,r)
    require(all(x.prec>K for x in [*data,*rows[0],*rows[1]]))
    return data,rows
def serialize(data,rows):
    def pack(a):return [a[i].str(360) for i in range(K+1)]
    return json.dumps([[pack(x) for x in data],[[pack(x) for x in row] for row in rows]])
def unpack(raw):
    ctx.prec=1350
    ctx.cap=K+1
    d,f=json.loads(raw)
    def parse(x):return S([B(t) for t in x])
    return [parse(x) for x in d],[[parse(x) for x in row] for row in f]
if __name__=='__main__' and len(sys.argv)>1 and sys.argv[1]=='chart':
    data,rows=generate()
    raw=serialize(data,rows)
    Path(sys.argv[2]).write_text(raw)
    print('chart',len(raw),flush=True)
    for row in rows:
        print('norm',sum(norm(x)*B('.23')**i for i,x in enumerate(row)).str(8),sum(sum(abs(t) for t in x.coeffs()[1:])*B('.04')**i for i,x in enumerate(row)).str(7))
    sys.exit()
def track(data,out,N,K,L,r,proposal=False):
    from fold105 import calc as fc
    global calc
    calc=fc
    ctx.prec=910 if proposal else 1220
    a,he,sig,b,ell,y=data
    seed,delayed,curr,final,prev=p.seed,p.delayed,p.curr,p.final,p.prev
    require(r*N*norm(he)<B('.0094') and norm(a-a[0].mid())<B("1.24")*r and norm(sig)<2 and norm(y)<2)
    c=1-2/(1+(2*a).exp());R=(-4*a).exp()
    P=(S([1]),S([1]),S([c[0]]),S([c[0]-2*a[0]]))
    require(mnorm(P)<3 and mnorm(inv(P))<3)
    if not proposal:
        src=Path('prefix114.py').read_text()
        ns=vars(p).copy()
        body=src[src.index("def seed("):src.index("def delayed(")]
        assert body.count("1e-210")==1
        exec(body.replace("1e-210","1e-301"),ns)
        seed=ns["seed"]
    x,dx=seed(N,he,sig,y,out,r)
    tail=B(10)**9*N*(B('1.02')/(B('.20')*B(N).sqrt()))**(L+1)
    require(tail<B('1e-252'))
    print('PASS tail majorant below 1e-252 at',N,flush=True)
    require(vn(dx)<2)
    if not proposal: print('seed errors',max(vn([w-mid(w) for w in pair]) for pair in (x,dx)).str(5),flush=True)
    if not proposal: require(all(vn([w-mid(w) for w in pair])<B('1e-300') for pair in (x,dx)))
    radii=[B(0),B(10)**-160]
    prod=(S([1]),S([]),S([]),S([1]));loss=B(0)
    unsigned=(B(1),B(0),B(0),B(1))
    coarse=B('1e-87')
    errs=[10*tail+B('1e-285')+B('1e6')*d*d for d in radii]
    x=mmid(x);dx=mmid(dx)
    for i in range(N-1,0,-1):
        (G,F),B1=delayed(x,a,c,R)
        t=prev(G,F,x[1],a,c)
        if not proposal:
            v=2+c-t[1];w=(2+c-G)/v
            f,fw,ft,_,_=calc(w,t[1],a,c,-2)
            Tc=mid(t[1]-(f-F)/(ft+fw*w/v))
            t=mid((2+c-G)/(2+c-Tc)-1),Tc
        (g,f),C=curr(t,a,c)
        require(vn(t)<2 and norm(1/(1+t[0]))<10,i)
        I=inv(C)
        require(mnorm(I)<1000 and mnorm(B1)<1000,i)
        U=mm(inv(P),mm(I,mm((-B1[0],-B1[1],B1[2],B1[3]),P)))
        a1,a2=mv(B1,dx)
        dt=mv(I,(-a1,a2))
        if proposal:
            x=mmid(t);dx=mmid(dt);continue
        require(vn(dt)<2 and vn([q-mid(q) for q in dt])<B('1e-300'),i)
        require((C[0][0]*C[3][0]-C[1][0]*C[2][0])<B('-.00001') and
                abs(t[1][0])<B('1.359') and t[0][0]>B('-.99'),i)
        require(vn((g+G,f-F))<B('1e-300'),i,vn((g+G,f-F)))
        require(mnorm(U)<1000)
        unsigned=mm(tuple(abs(u[0]) for u in U),unsigned)
        if i%2==0 or i==1:
            Q=mm(U,last) if i%2==0 else U
            W=mm(Q,prod)
            prod=mmid(W)
            loss=mnorm(Q)*loss+mnorm(tuple(a-b for a,b in zip(W,prod)))
        E=[B('1e-285')+B('1e19')*(d+v)**2 for d,v in zip(radii,errs)]
        require(all(2*w<=d+v for w,d,v in zip(E,radii,errs)),i)
        one=[mnorm(U)*v+2*w for v,w in zip(errs,E)]
        if i%2==0:
            pair=mnorm(mm(U,last))
            coarse=(pair+B('1e-16'))*coarse+B('1e-77')
            require(coarse<B('1e-60'))
            cur=[min(q,pair*v+mnorm(U)*2*z+2*w)
                 for q,v,z,w in zip(one,older,saved,E)]
        else:
            older,saved,last=errs,E,U
            cur=one
        require(all(z<B('1e-30') for z in one),i,max(one))
        errs=cur

        x=mmid(t);dx=mmid(dt)
    (G,F),B1=delayed(x,a,c,R)
    Gy,Fy=mv(B1,dx)
    T=S([B('.88048')])
    for _ in range(10):
        (_,D),(_,_,_,Dt)=final(G,F,T,a,c)
        T=mid(T-D/Dt)
    (f,D),(g1,g2,t1,t2)=final(G,F,T,a,c)
    M=(g1*Gy-Fy,t1,g2*Gy,t2)
    if proposal:return mid(y-mv(inv(M),(f,D))[0])
    print('coarse',coarse.str(7),flush=True)
    print('errors',errs[0].str(6),errs[1].str(6),'residual',vn((f,D)).str(7),flush=True)
    require(errs[0]<B('1e-240') and errs[1]<B('1e-240'),errs)
    require(vn((f,D))<B('1e-175') and mnorm(inv(M))<10)
    require(norm(T)<1 and norm(1/(2+c-T))<1 and norm((2+c-G)/(2+c-T))<B('2.1'))
    require(B('1.8213')<y[0]<B('1.8214') and B('.88')<T[0]<B('.881'))
    # Exact transfer of uncertainty x_1 through the eliminated pair.
    H=mm((g1,S([-1]),g2,S([])),B1)
    require(mnorm(H)<1000 and mnorm(B1)<100)
    require(norm(he)<B('1.001'))
    # Diagnostic on the checked centers, before any coefficient extraction.
    product=tuple(x+S([B(0,loss.upper())]*(K+1)) for x in prod)
    C0=mm(inv(M),mm(H,P))
    row=[he*x/2 for x in mm(C0,product)[:2]]
    unrow=mm(tuple(abs(x[0]) for x in C0),unsigned)[:2]
    print('terminal column, centered linear response in stripped scaled mesh')
    for j in (0,16,32,47):
        print('degree',j,'absolute row sum',sum(abs(x[j]) for x in row).str(7))
    print('constant row with separate absolute factors',(sum(unrow)*abs(he[0])/2).str(7))
    print('matrix propagation enclosure error',loss.str(6))
    print('PASS finite regular chain, terminal slopes, negative determinants and stationary inverse')
    print('PASS both propagated bounds at site 1 below 1e-240')
    pred=y-mv(inv(M),(f,D))[0]
    require(norm(pred-mid(pred))<B('1e-250'))
    return mid(pred)
def run(raw):
    data,out=unpack(raw)
    # Archive was generated at 2^-16. Use a smaller ball on the orbit.
    r=B(2)**-18
    scale=lambda x:p.subst(x,B(1)/4)
    data=[scale(x) for x in data]
    out=[[scale(x) for x in row] for row in out]
    a,he,sig,b,ell,y=data
    ctx.cap=17
    y1=track([S(x.coeffs()[:17]) for x in data],[[S(x.coeffs()[:17]) for x in row] for row in out],N,16,L,r,True)
    ctx.cap=K+1
    ctx.prec=1350
    y0=S(y1.coeffs()+y.coeffs()[17:])
    require(len(y1.coeffs())==17)
    y2=track([a,he,sig,b,ell,y0],out,N,K,L,r)
    trial=Path('trial108/coeff108-1150.txt').read_text().splitlines()
    u=he*(y-y2)/2
    require(u.prec>=K+1 and len(trial)>=K+1)
    require([int(t.split()[0]) for t in trial[:K+1]]==list(range(1,K+2)))
    for j in range(1,K+2):
        z=B(trial[j-1].split()[1])+(u[j-1]+B(0,'4e-236'))/r**(j-1)
        if not (((-1)**j if j<=2 else (-1)**(j+1))*z>0):break
        print('B',j,z.str(10))
        if j==50:
            require(B('-7.1e30')<z<B('-4.3e30'))
            print('PASS -7.1e30 < B50 < -4.3e30')
    require(j>=51)
    print('first unchecked',j)
if __name__=='__main__':
    import hashlib
    if len(sys.argv)>1:
        raw=Path(sys.argv[1]).read_bytes()
    else:
        raw=Path("chain117.json").read_bytes()
    require(hashlib.sha256(raw).hexdigest()=="6fc158fc6f16e10ebe87f60e5ecdf62518b004e9b4812836b305dbb78989b1e8","chart digest")
    run(raw.decode('ascii'))
