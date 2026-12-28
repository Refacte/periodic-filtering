"""Integer phase and rational sign witness for Theorem 221.
Uses the signed prefix through 25, Theorem 214, Section 672, and the
monotonicity + scalar bounds from Sections 569-570 and gauge116.log.
No import of either Fourier reader, recovered signs, or gauge polynomial.
Run with python -B third123.py from the working edition directory.
"""
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
from math import isqrt,factorial
import csv,json,gzip
if not __debug__: raise ValueError("Enable checks")
D=10**1220
N=429
rho=Q(6381510,10**12)
a=rho*4096
def atan(d):
    assert 5<=d and d**2001>D
    return sum((-1)**j*(D//(d**(2*j+1)*(2*j+1))) for j in range(1000))
pi0=16*atan(5)-4*atan(239)
# At most 1001 units per arctangent after scaling by D.
piLo=Q(pi0-21000,D)
piHi=Q(pi0+21000,D)
assert Q('3.141592653589793')<piLo<piHi<Q('3.141592653589794')
piLo=Q('3.141592653589793')
piHi=Q('3.141592653589794')
def phases():
    # Floor Taylor terms for exp(i*theta), then multiply successively.
    x=2*pi0//N
    assert 0<x<D//50 and 2*21000<N*99
    assert 50**641*factorial(641)>2*D
    t=D
    b=c=0
    for i in range(641):
        if i%2:c+=(-1)**(i//2)*t
        else:b+=(-1)**(i//2)*t
        t=t*x//(D*(i+1))
    assert b*b+c*c<=(D+3000)**2
    u,v=D,0
    out=[]
    for j in range(N):
        out.append((u,v))
        u,v=(u*b-v*c)//D,(u*c+v*b)//D
    assert abs(u-D)+abs(v)<10**7
    return out
def decimal_box(s):
    assert s[0]=='[' and s[-1]==']'
    v,e=s[1:-1].split('+/-')
    return Q(v.strip() or 0),Q(e.strip())
def data():
    # The production proof used a back-parsed Arb enlargement, not just
    # the decimal radius. Include the entire writer ball in each rectangle.
    import flint
    assert flint.__version__=='0.9.0' and flint.__FLINT_VERSION__=='3.6.0'
    from flint import ctx,arb as B
    ctx.dps=1180
    def exact(d):
        m,f=d.man_exp()
        return int(m)*Q(2)**int(f)
    # Exact charges for the original chart C, including the maximum
    # of dJ,dO,dF after independently charging terminal and local defects.
    def debit(term,local,fold):
        dJ=9*Q("4.68e10")*(4*term+2*(21000-2450)*10*local)
        dO=3000*local
        return 88000*dJ+77000000*dO+Q("4.008")*fold+8*max(dJ,dO,fold)
    full=debit(Q('1e-1150'),Q('1e-1130'),Q('1e-1120'))
    fine=debit(Q('1e-1153'),Q('1e-1154'),Q('1e-1135'))
    assert full<Q('1.38e-1108') and fine<Q('1.39e-1132')
    def check(s,narrow=False):
        c,r=decimal_box(s)
        ctx.dps=1180
        writer=B(s)
        ctx.dps=1260
        reader=B(s)
        budget,paid,cap=(Q('2e-1132'),fine,Q('1.02e-1131')) if narrow else (
            Q('1e-1107'),full,Q('1.02e-1106'))
        assert 0<r<cap
        assert abs(exact(writer.mid())-c)+exact(writer.rad())<cap
        assert abs(exact(reader.mid())-c)+exact(reader.rad())<cap
        lost=abs(exact(writer.mid())-exact(reader.mid()))+exact(writer.rad())-exact(reader.rad())
        assert max(0,lost)+paid<budget
        return c,lost,reader
    tab=list(csv.DictReader(Path('Timings122.csv').read_text().splitlines()))
    assert [int(t['node']) for t in tab]==list(range(215))
    out=[]
    loss=[]
    fl=[]
    for i,t in enumerate(tab):
        w,e=decimal_box(t['chart_width'])
        assert w+e<Q('1.89e-1191')
        buf=Path('circle122',f'node-{i}.log').read_bytes()
        assert sha256(buf).hexdigest()==t['sha256']
        hdr,re,im=buf.decode('ascii').splitlines()
        assert hdr==f'PASS coupled grid 429 node {i} at 6381510e-12'
        point=[]
        for name,l in [('real',re),('imag',im)]:
            p=f'sample {i} {name} '
            assert l.startswith(p)
            s=l[len(p):]
            c,lost,u=check(s)
            assert decimal_box(s)[1]==Q("1.01e-1106")
            loss.append(lost)
            if i in (0,53,107,214):
                ss=Path('narrow122',f'node-{i}.log').read_text().splitlines()
                k=1 if name=='real' else 2
                assert ss[0]==hdr and ss[k].startswith(p)
                _,excess,v=check(ss[k][len(p):],True)
                fl.append(excess)
                assert u.contains(v)
            assert abs(c)<Q('1e-78')
            m=c*D
            assert m.denominator==1
            point.append(m.numerator)
        out.append(tuple(point))
    assert len(loss)==430 and len(fl)==8
    assert max(loss)<Q('2e-1261') and max(fl)<Q('2e-1261')
    print('PASS standard and narrow erosion. Positive losses: standard',sum(a>0 for a in loss),'narrow',sum(a>0 for a in fl))
    assert out[0][1]==0
    raw=gzip.decompress(Path('jets118.gz').read_bytes())
    assert sha256(raw).hexdigest()=='c4a5196e906b9ebd5fd57b3ad38a4d45288c73ad38516c6f20e2d533d7564dbb'
    row=json.loads(raw)[-1]
    assert row[0]==0 and len(row[1])==63
    ctx.prec=340
    trial=[]
    for j,p in enumerate(row[1]):
        m=exact(B(p).mid())
        c,r=decimal_box(p)
        assert abs(m-c)<r
        trial.append(m*2**(18*j))
    return out+[(m,-n) for m,n in out[:0:-1]],trial
def certify():
    grid,trial=data()
    assert len(grid)==N
    table=phases()
    assert isqrt(21000*10**10)>14490000
    # Upper bound for the replacement on |epsilon|=2^-12.
    budget=(Q(21000,2450)**33*10**9*21000
             *(Q('1.187')/(Q('.0259')*Q('144.9')))**2002*9*2*88008/Q('.81'))
    alias=Q('2e-55')*a**429/(1-a**429)
    b=Q('4503063780.4878928094')
    b0,b1=b-Q('1e-8'),b+Q('1e-8')
    pref={}
    for s in Path('prefix114.log').read_text().splitlines():
        if s.startswith('B '):
            _,n,box=s.split(' ',2)
            n=int(n)
            c,r=decimal_box(box)
            if n>=3:
                assert (-1)**n*c+r<0
                pref[n]=1
    assert sorted(pref)==list(range(3,26))
    print('PASS orders 3-25 by earlier signed interval prefix')
    print('PASS all 215 node file digests and 430 back-parsed coordinate rectangles')
    print('PASS 63 dyadics and integer 429th root, error below 1e-1210')
    for n in range(26,248):
        k=n-1
        dot=cost=0
        for j,(m,p) in enumerate(grid):
            u,v=table[(j*k)%N]
            dot+=m*u+p*v
            cost+=abs(u)+abs(v)
        # Rotate by the conjugate. Work directly in epsilon units.
        value=Q(dot,N*D*D)/rho**k
        noise=(Q('1.02e-1106')*Q(cost,N*D)+Q('1e-1280'))/rho**k
        cut=budget*(k+1)*Q(21000,2450)**k
        err=noise+4096**k*(cut+alias)
        center=(-1)**k*(value+sum(c/(n-l) for l,c in enumerate(trial[:n]))/2)
        # Only the earlier global upper envelope, and positivity from
        # degree four, enhanced by monotonicity from 229.
        h=isqrt(n*10**40)
        upper=Q('.15443108733')*10**20/(n*h*Q('.202895118378028313')**n)
        lower=Q('.15060864')*10**20/(n*(h+1)*Q('.20290')**n) if n>=229 else Q(0)
        sm=n*h*Q('.202895118378028313')**n/10**20
        lg=n*(h+1)*Q('.202895118378028314')**n/10**20
        tl=min(-(center+err)*sm,-(center+err)*lg)
        tu=max(-(center-err)*sm,-(center-err)*lg)
        if n in (229,230):
            base=159082212894437 if n==229 else 107132104572872
            assert base<tl*10**15<=tu*10**15<base+1
            print(n,'amplitude endpoints in 1e-15',tl*10**15//1,-(-tu*10**15//1))
        if n<229:assert tl>Q('.165'),n
        if n>230:assert tu<Q('-.013'),n
        lo,hi=center-err+lower,center+err+upper
        assert lo<hi
        if n<=229:assert hi<0,n
        else:assert lo>0,n
        wl=(2*piLo**2)**k/(factorial(n-4)*227*226*b1)
        wh=(2*piHi**2)**k/(factorial(n-4)*227*226*b0)
        L,H=(wh*lo,wl*hi) if n<=229 else (wl*lo,wh*hi)
        if n in (26,228,229,230,231,246,247):
            print(n,'scaled outward thousandths',L*1000//1,-(-H*1000//1))
    # Additional hypothesis for this step: outward decimal interval
    # printing with ARB_STR_MORE as in the reviewed FLINT 3.6.0 source.
    # The padded output enclosure costs at most 1.01e-1106. The writer
    # deliberately included 1e-1106 before printing. Add the projection
    # debit to 1e-1108. See SignReview123.md.
    assert n==247 and k==246
    squeezed=err-noise+(Q('2.38e-1108')*Q(cost,N*D)+Q('1e-1280'))/rho**k
    newL=wl*(center+lower-squeezed)
    newH=wh*(center+upper+squeezed)
    assert Q('29.5470')<newL<=newH<Q('29.8373')
    assert newL*227*226/(245*244)-Q('24.6662')>Q('.690')
    assert newH*227*226/(245*244)-Q('24.6661')<Q('.940')
    print('PASS outward padded printer hypothesis gives 29.5470<X247<29.8373 and .690<d245<.940')
    print('PASS 26-229 negative, 230-247 positive with no gauge coefficient reconstruction')
if __name__=='__main__':certify()

