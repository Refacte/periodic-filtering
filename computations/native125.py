"""Theorem 230, independent direct checks and the two-component estimate.
The execution and chart assumptions in NativeReview125.md are required.
Run from the edition root. No input is generated here.
"""
from pathlib import Path
from math import factorial
from fractions import Fraction as Q
from hashlib import sha256
import csv,json,gzip,flint
from flint import arb as B,acb as C,arb_series as S,ctx
if not __debug__:raise RuntimeError
assert (flint.__version__,flint.__FLINT_VERSION__)==('0.9.0','3.6.0')
def read(name,key,packed=False):
    f=Path(name).read_bytes()
    if packed:f=gzip.decompress(f)
    assert sha256(f).hexdigest()==key
    return f
def bq(v):
    return B(v.numerator)/v.denominator
def fexact(x):
    assert x.is_exact()
    n,e=x.man_exp()
    return int(n)*Q(2)**int(e)
buf=json.loads(read('jets118.gz','c4a5196e906b9ebd5fd57b3ad38a4d45288c73ad38516c6f20e2d533d7564dbb',True))
assert [r[0] for r in buf]==list(range(2450,-1,-1))
for n,p in [(1176,3910),(1180,3923),(1200,3990)]:
    ctx.dps=n
    assert ctx.prec==p
    assert 2**(p-1)>10**n
ctx.prec=340
Y=[fexact(B(t).mid())*2**(18*k) for k,t in enumerate(buf[-1][1])]
assert len(Y)==63
assert sum(abs(x)*Q(2)**(-12*k) for k,x in enumerate(Y))<2
assert sum(abs(x)*Q(2)**(-12*k) for k,x in enumerate(Y) if k)<Q('.00007')
assert sum(k*abs(x)*Q('1e-5')**(k-1) for k,x in enumerate(Y) if k)<Q('.277')
def indata():
    pos=list(csv.reader(Path('positions124.csv').read_text().splitlines()))
    times=list(csv.DictReader(Path('Timings122.csv').read_text().splitlines()))
    assert len(pos)==216 and len(times)==215
    assert sha256(Path('positions124.csv').read_bytes()).hexdigest()=='4efe5e76e84709bc9b84e636bfa11264264fb8ca9408ad8c49eb717363e0de9c'
    for i in range(215):
        j,x,a,y,b=map(int,pos[i+1])
        assert j==int(times[i]['node'])==i
        raw=read('circle122/node-%d.log'%i,times[i]['sha256'])
        out=[]
        for k,l in enumerate(raw.decode().splitlines()[1:]):
            v=l.split(None,3)
            assert v[:3]==['sample',str(i),('real','imag')[k]]
            t=v[3]
            c,r=t[1:-1].split('+/-')
            c=Q(c.strip() or 0)
            ctx.dps=1180
            u=B(t)
            assert abs(fexact(u.mid())-c)+fexact(u.rad())<Q('1.02e-1106')
            if c:
                assert Q('6e-88')<abs(c)<Q('3e-80')
                assert (10**1191*c).denominator!=1
                # Directed tests on either side of the printed center.
                e=fexact(u.mid())
                def report(x):
                    c0=bq(x).mid()
                    v=(c0+B(0,'1e-1106')).str(1114,more=True)
                    return fexact(c0),Q(v[1:-1].split('+/-')[0])
                a0,ca=report(e-Q('1e-1191'))
                a1,cb=report(e+Q('1e-1191'))
                assert ca<c<cb and c-Q('2e-1191')<a0<c<a1<c+Q('2e-1191')
            else: assert (i,k)==(0,1)
            out.append(c)
        assert len(out)==2
        yield i,((x,a),(y,b)),out
def verify():
    samples=[]
    ncoords=0
    for i,p,c in indata():
        ctx.dps=1360
        y=C(*(B(n)*B(2)**a for n,a in p))
        assert y.is_exact()
        r=B(6381510)/10**12
        z=r*(C(0,B.pi()*2*i/429)).exp()
        assert i==0 or (abs(z.real)>B('1e-8') and abs(z.imag)>B('1e-8'))
        h=-(1-z).log()
        assert B('6e-6')<abs(h)<B('1e-5')
        # Independent evaluation by direct powers, inverse by residual separation.
        a=sum(bq(t)*z**j for j,t in enumerate(Y))
        d=y-a
        q=h*d/(2*z)
        if i==0:assert q.real>B('2e-80') and q.imag.is_zero()
        assert abs(d)<B('3e-79') and abs(q)<B('4.5e-80')
        assert abs(q-C(*map(bq,c)))<B('1e-1190')
        for n,e in p:
            if not n:assert (i,n,e)==(0,0,0);continue
            assert 2**3909<abs(n)<2**3910
            assert Q(2)**e>Q('1.39e-1185')
            ncoords+=1
        samples.append(q)
    assert ncoords==429
    assert Q('1.42')**2>2
    assert 2*Q('6.4e-6')/Q('6e-6')*(Q('1.42e-1186')+Q('1e-1190'))<Q('1.39e-1185')
    print('PASS 215 dyadics, 429 nonzero coordinates, candidate discrepancy below 1e-1190')
    print('PASS 858 decimal comparison tests, 1e-1186 coordinate input suffices for lattice separation')
    return samples
def checkframe():
    from chain117 import unpack
    from prefix114 import inv,mm,curr
    d,_=unpack(read('chain117.json','6fc158fc6f16e10ebe87f60e5ecdf62518b004e9b4812836b305dbb78989b1e8'))
    ctx.prec=340
    ctx.cap=230
    a=S([x*B(32)**j for j,x in enumerate(d[0].coeffs())])
    c=1-2/(1+(2*a).exp())
    p,q=c[0].mid(),(c[0]-2*a[0]).mid()
    ctx.cap=2
    a,c=S([a[0],a[1]]),S([c[0],c[1]])
    Pinv=inv((S([1]),S([1]),S([p]),S([q])))
    u=v=B(0)
    for _,f,g,*_ in buf[1:-1]:
        state=tuple(S([B(t[0]).mid(),B(t[1]).mid()*128]) for t in (f,g))
        _,D=curr(state,a,c)
        Qj=mm(Pinv,inv(D))
        def bound(k):
            return max((abs(Qj[i][k])+abs(Qj[i+1][k])).upper() for i in (0,2))
        u=max(u,bound(0))
        v=max(v,bound(1))
    print('regular first coefficients',v.str(8));assert u<B('2.86') and v<B('.01')
    print('PASS 2449 regular inverse preconditioners at zero',u.str(8))
    return p,q
def critical():
    p,q=checkframe()
    ns={}
    src=read('infinity100.py','2f478a91eb94e164edcf7572a67b6fb41d372075e0925862b1fb97377669d621').decode('utf-8-sig')
    exec(src.split("print('PASS transformed")[0],ns)
    def price(A):
        a,b,c,d=A
        return max((abs(q*a-c)+abs(q*b-d)).upper(),(abs(c-p*a)+abs(d-p*b)).upper())/abs(p-q)
    assert price(ns['P0'])+B('.024')*price(ns['P1'])<B('1.361197')
    assert price(ns['P0'])+B('.0205')*price(ns['P1'])<B('1.359')
    def pre(v):
        return [t/(q-p) for t in ns['mul']([q,-1,-p,1],v)]
    G=pre(ns['P0'])
    L=pre(ns['P1'])
    for k,b0 in enumerate(['1.347','1e-90','1e-90','1.001']):
        assert abs(G[k])<B(b0)
    assert G[0]>B('1.3456')
    for k,b0 in enumerate(['.148','.502','1e-90','1e-90']):
        assert abs(L[k])<B(b0)
    H,H0=ns['H'],ns['H0']
    h=B('.0205')
    T=[v/H0 for v in H]
    assert all(t.prec>=32 for t in T)
    tail=B('1e16')*(5*h)**32/(1-5*h)
    for i,(v,c) in enumerate(zip(T,['1.526','.722','.0035','.023'])):
        low=2 if i<2 else 0
        if low:
            assert (v[0]-(1 if i==0 else 0)).contains(0) and v[1].contains(0)
        bound=(sum(abs(v[k])*h**k for k in range(low,32))+tail)/h**low
        assert bound<B(c)
        if i==0:
            h2=v[2]-(bound-abs(v[2]))
            assert h2>B('1.474')
            print('lower critical quadratic coefficient including remainder',h2.str(8))
        print('critical',i,bound.str(8))
    W=[u/H0 for u in ns['adj'](ns['AP'])]
    assert all(t.prec>=32 for t in W)
    J=[sum(abs(v[k])*h**k for k in range(32))+tail for v in W]
    assert J[0]+B('1.11')*J[1]<B('1.086') and J[2]+B('1.11')*J[3]<B('.551')
    assert B('.95')<ns['a']<B('.958')
    lower=[2*abs(t[0])-J[i] for i,t in enumerate(W)]
    assert lower[0]>0 and lower[1]>0
    assert lower[0]+lower[1]/B('.958')**2>B('1.021')
    assert B('1.086')/B('.9998')<B('1.087')
    print('critical raw inverse row sums', (J[0]+B('1.11')*J[1]).str(8), (J[2]+B('1.11')*J[3]).str(8))
    return p,q
def transfer():
    ctx.dps=90
    J,M=2450,21000
    a=B(6381510)/10**12
    assert B('.207')/(1-a/B('.007'))*B('.6')**270+(B('.024')/B('.23'))**61<B('1e-40')
    x=B('.02')*a+B('4e-11')
    h=B('.013')*a+B('.0001')/J
    y=x+B('2.23')*h
    d=B('1.24')*a
    A=(B('4.4')+B('41.4')*B('1.002'))*d**2/(2*(B('.05')-d))
    delta=B('9.4e-6')
    assert B('1.1')*(B('20.9')*d+B('22.5')*x)<B('.0002')
    assert (B('.48')*d+B('1.1')*(A+B('22.5')*B('1.002')*x+B('4.6')*y+B('1.4')*h))/B('.99')<delta
    v=w=sv=sw=B('4e-20')
    charge=B('1.11')**2
    for j in range(M-1,J-1,-1):
        t=(j+32)*a/(1-a)
        b=1/((j-32)*(2-t.expm1()/t))
        assert 0<b<B('.0205')**2
        v,w=(1+B('1.526')*b+delta)*v+(B('.722')*b+delta)*w+charge,(B('.0035')+delta)*v+(B('.023')+delta)*w+charge
        sv,sw=(1+B('1.526')*b+delta)*sv+(B('.722')*b+delta)*sw+B('1.087'),(B('.0035')+delta)*sv+(B('.023')+delta)*sw+B('1.087')
    assert sv<294000 and sw<1100
    print('PASS sharper scaled terminal state',sv.str(9),sw.str(9))
    assert v<334000 and w<1200
    print('PASS scaled terminal state',v.str(9),w.str(9))
    t=2048*a
    assert 3+3000*t<43 and 58733+88000*t<60000
    assert 14000000000*B(2)**(-229)+B(78000000)/(10**9-1)<B('.08')
    def debit(dj,do):
        return 77000000*do+60000*dj+B('4.008')+B('.08')*max(dj,do,B(1))
    old=B('1.4')*(560*4*B('1e-30')+2800000*charge*B('1e-10'))
    assert debit(old,B('90e-10'))+B('.2')<34
    ans=debit(B('1.362')*334000*B('1e-10'),B('43e-10'))+B('1e-60')
    assert ans<B('7.15')
    assert B('2.86')+B('.01')*t+3000*t*t<B('3.38')
    assert 58733+t*(88000-58732)<59120
    assert B('3.939')+t*(B('4.008')-B('3.938'))<B('3.94')
    defect=B('1.4e10')*(B('1e-76')+B(2)**(-229)*10**12+B('1e-57')+16*10**15*B('6e-69'))
    assert defect<B('2e-42')
    assert 78000000*defect/(1-defect)+14000000000*B(2)**(-229)<B('1e-30')
    opt=(77000000*B('3.38')+59120*B('1.359')*294000)*B('1e-10')+B('3.94')+B('2e-30')
    assert opt<B('6.33')
    print('refined budget',opt.str(12))
    print('PASS old and new complex price, improved units 1e-1120',ans.str(9))

def arithmetic():
    # Sufficient scalar inequalities for the writer paths in MidReview124.
    # They do not inspect compiled code or recover the old path residuals.
    e=Q('1e-1180'); unit=Q('1e-1190')
    assert Q('4096')*Q('6.4e-6')<Q('.027')
    assert Q('6e-1200')/(1-Q('.027'))<Q('1e-1199')
    assert Q('.277')*2*unit+Q('1e-1199')<Q('6e-1191')
    xn=Q('1e-5')*(Q('6e-1191')+Q('4e-79')*e)+2*unit*Q('3e-79')+Q('5e-84')*e
    vd=4*unit+Q('2e-5')*e
    assert xn<Q('1e-1195') and vd<Q('1e-1184')
    assert (xn+Q('4.5e-80')*vd)*10**5<2*unit
    assert ((1+e)**2/(1-e/8)-1)<10*e
    p=3923
    assert ((2*6381510)**2%5==0) and (Q(2*6381510,10**12)**2).denominator%5==0
    assert (1+Q(2)**-20)**20<2
    a=Q('1e-1189')
    assert 4*(Q('.027')*a+4096*(Q('.0001')+a)*unit+Q('6e-1200'))<a
    assert 2*(Q('1e-5')*5*a+(Q('4e-79')+5*a)*unit+Q('5e-84')*e)<Q('1e-1191')
    assert 4*2**3672<10**1106 and min(p,3672+30)>=3702
    assert 5*Q('1e-80')*max(Q(2)**-3701,10*e)<unit
    assert 5**1250<2**3730
    assert Q(2)**-3728/(1-Q(2)**-3728)<Q(2)**-3727
    assert (1+Q(2)**-3727)*(1+Q(2)**-3729)-1<Q(2)**-3726
    assert Q('1e-79')*(Q(2)**-3726+Q('2e-1113'))+unit<2*unit
    assert 5*unit<Q('1e-1189')
    print('PASS Horner, quotient, real radius, scaling and formatter budgets under the writer model')

def fold():
    src=read('larger119.py','8fa7e0e18e234d3777991d1733bf7a950ddf260d7791f3cd649f9aef09b3fef2').decode('utf-8-sig')
    src=src.split("    for j in [0,47,62,120,180,228,229]")[0].replace("    cols=[None]*J", """    # Retain the full degree-229 rate, frame and time before taking constant terms.
    ctx.cap=1
    def cst(t):return S([t[0]])
    a,c,R,he,T=map(cst,(a,c,R,he,T))
    P,Pinv=tuple(map(cst,P)),tuple(map(cst,Pinv))
    dy,x,zJ=tuple(map(cst,dy)),tuple(map(cst,x)),tuple(map(cst,zJ))
    cols=[None]*J""").replace("for i in range(K+1))\n    print('gains'", "for i in range(1))\n    print('gains'")
    ns={}
    exec(src+"    return I0[0][0],I0[1][0],row[0][0],row[1][0],P[2][0],P[3][0]",ns)
    import contextlib,io
    with contextlib.redirect_stdout(io.StringIO()):
        x,y,r,s,p,q=ns['main']("jets118.gz",11)
    print('fold inverse(1,1)',x.str(10),'and (1,2)',y.str(8),'terminal row',r.str(10),s.str(10))
    assert abs(x)>B('7.87')
    assert B('7.8764')<abs(x) and abs(x)+abs(y)<B('7.878')
    assert abs(y)<B('1e-75')
    assert 58167<abs(r)<58168 and abs(s)<566 and 58732<abs(r)+abs(s)<58733
    return p,q

def sensitivity():
    ctx.dps=90
    R=B(2)**-12
    rho=B(6381510)/10**12
    assert (R/rho)**250<10**396
    assert 3*B('4.68e10')*(4+2*(21000-2450))*B('1e-733')<B('6e-718')
    assert B('7.8764')/2-B('1e-30')>B('3.938')
    assert 58167*(B('1.3456')-B('.148')*B('.0205'))-B('1e-20')>78000
    assert 58168*B('.502')*B('.0205')+566*B('1.001')+B('1e-20')<B('.016')*78000
    iv=B('1.1')*B('22.5')*B('4e-11')
    assert iv<B('1e-9')
    assert B('1.1')*(B('4.6')+B('22.5')*B('1.002'))*B('4e-11')/(1-iv)<B('3e-9')
    assert iv*B('1.086')/(1-iv)<B('3e-9')
    gain=B(78000); ratio=B('.016'); total=B(0)
    for j in range(2450,21000):
        total+=gain*(B('1.02')-B('.56')*ratio)
        g=1+B('1.474')/(j+32)-B('3e-9')-B('.003501')*ratio
        assert g>1
        ratio=(B('.722')/(j-32)+B('3e-9')+B('.02301')*ratio)/g
        gain*=g
        assert 0<ratio<B('.001')
    cost=total*B('1e-10')+B('3.938')
    print('lower summed upper row norm',total.str(11),'joint lower units',cost.str(10))
    assert cost*B('.99999')>B('5.5')
    from project122 import ff
    den=B('4503063780.4878928094','1e-8')*226*227
    for n in (250,251):
        k=n-1
        factor=(2*B.pi()**2)**k/(den*factorial(n-4)*rho**k)
        width=factor*B('5.5e-1120')
        step=width*226*227*ff(n-2,11)/((n-2)*(n-3)*2*ff(246,10))
        print(n,'absolute shift exceeds X',width.str(10),'u',step.str(10))
        if n==250:
            assert width>B('.362') and step>39
        if n==251:
            assert width>4542 and step>510000

def readout(samples,price):
    from project122 import bounds,ff
    print('Fourier bound in units 1e-1120',price)
    ctx.dps=1320
    row=[bq(x) for x in Y]
    r=B(6381510)/10**12
    a=4096*r
    den=B('4503063780.4878928094','1e-8')*226*227
    X={};Z={};rem={}
    phases=[C(0,-B.pi()*2*i/429).exp() for i in range(429)]
    def pp(x):return x.lower().str(11),x.upper().str(11)
    for n in range(245,252):
        k=n-1
        w=(-1)**k*((samples[0].real+2*sum((samples[i]*phases[(k*i)%429]).real for i in range(1,215)))/(429*r**k)+sum(x/(n-l) for l,x in enumerate(row))/2)
        cutoff=(B(21000)/2450)**(k+33)*10**9*21000*(B('1.156')/(B('.0259')*B(21000).sqrt()))**2002
        alias=B('2e-55')*a**429/(1-a**429)
        err=B(price)*B('1e-1120')/r**k+4096**k*(alias+cutoff*18*(k+1)*88008/B('.81'))
        lo=B('.15060864')/(n*B(n).sqrt()*B('.20290')**n)
        hi=B('.15443108733')/(n*B(n).sqrt()*B('.202895118378028313')**n)
        fac=(2*B.pi()**2)**k/(den*factorial(n-4))
        x=(w+B(0,err)+lo.union(hi))*fac
        X[n]=x
        m=n-2;rem[m]=x*226*227/(m*(m-1))-bounds(m)[0];Z[m]=rem[m]*ff(m,11)/(2*ff(246,10))
        print(n,'X',*pp(x),'Z',*pp(Z[m]),'d',*pp(rem[m]))
        if m>=245:print('u',m,*pp(Z[m]-Z[m-2]))

    assert B('29.10570')<X[249]<B('29.10579') and B('28.3528')<X[250]<B('29.2960') and X[251].contains(0)
    assert B('.73535')<rem[247]<B('.73544') and B('.279')<rem[248]<B('1.119')
    assert all(-2<Z[m]-Z[m-2]<0 for m in (245,246,247))
    assert B('-52.073')<Z[248]-Z[246]<B('50.004')
    assert B('.73536')<rem[247]<B('.73543') and B('.30388')<rem[248]<B('1.09375')
    assert B('90.8171')<Z[247]<B('90.8255') and B('39.2714')<Z[248]<B('141.3464')
    if price=='6.33':
        assert B('29.10571')<X[249]<B('29.10579') and B('28.4069')<X[250]<B('29.2419')
        assert B('.34917')<rem[248]<B('1.04845')
        assert B('45.1246')<Z[248]<B('135.4932')
        assert B('-46.220')<Z[248]-Z[246]<B('44.150')
    print('PASS independent Fourier enclosures through 250 under the physical and writer premises')

def anchors():
    from project122 import ff,bounds
    ctx.dps=110
    def phi(m):return B(ff(m,11))/(2*ff(246,10))
    for j,U,L,H in [(247,'90.8171','454.7515','1665.3768'),(248,'39.2714','464.4254','1694.7995')]:
        def price(n):
            m=j+2*n
            return bounds(m)[0]*phi(m)+B(U)
        peak=price(18)/18
        energy=price(9)/3
        assert peak>B(L) and energy>B(H)
        for n in range(1,1+(599-j)//2):
            if n!=18: assert price(n)>peak*n
            if n!=9: assert price(n)>energy*B(n).sqrt()
        assert bounds(600)[1]<B('.01') and B('.99')*phi(600)/600>energy>peak
        print('anchor',j,'lower thresholds at 18 and 9',L,H)
if __name__=='__main__':
    arithmetic()
    samples=verify()
    p,q=critical()
    transfer()
    p0,q0=fold()
    assert p==p0 and q==q0
    sensitivity()
    for price in ('7.15','6.33'):
        readout(samples,price)
    anchors()
