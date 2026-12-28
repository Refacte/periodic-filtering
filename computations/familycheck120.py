"""Odd-site sign classification for terminal slots 0 to 229.
Run in the edition root with assertions on, using python-flint."""
from family119 import B,S,K,rescale,ctx,kernels,hull,get,enclose
from flint import arb_mat
if not __debug__:raise RuntimeError("enable assertions")

M,N=13100,160
START=M+1
END=(M*1024)//9
assert END%2==0
def sign(k):return -1 if k and k%4<2 else 1

def value(u,data,base):
    # Normalized argument u=sqrt(13100/m), Chebyshev nodes are interior.
    ctx.cap=230;ctx.prec=220
    y,sigma,rows=data
    L,D=base
    q=u*u/M
    lm=-q*q.log()
    l=q*2*B.pi()
    Y,sg=rescale(y,l),rescale(sigma,65536*l)
    e=S([0]+[l**(i-1)/i for i in range(1,230)])
    def F(v):return 1+q*Y+sg*(lm+q*(v.log()+L(e*v)))
    p=S([1])
    for _ in range(15):p=F(p)
    p=S([B(p[i].mid(),p[i].rad()*B('1.10')+B('1e-35')) for i in range(230)])
    t=F(p)
    assert abs(p[0]-1)<B('.005') and all(p[i].contains(t[i]) for i in range(230))
    ss=p.rsqrt()*D(e*p)
    s=-u/B(M).sqrt()*ss
    assert all(f.prec>K for f in (p,t,ss,s,e))
    out=[]
    for row in rows:
        g=S([])
        for z in row[:0:-1]:g=g*s+rescale(z,65536*l)
        vals=g*ss
        assert vals.prec>K
        out.extend(sign(i)*vals[i] for i in range(230))
    assert all(x.rad()<B('1e-28') for x in out)
    return out

def interpolate(data,base):
    ctx.prec=240
    # x_j=cos((2j+1) pi/(2N)), u=(35+29*x_j)/64.
    c=[(B(k)/(2*N)).cos_pi() for k in range(4*N)]
    f=arb_mat([value((35+29*c[2*i+1])/64,data,base) for i in range(N)])
    w=arb_mat([[c[((2*i+1)*j)%(4*N)]*((1 if j==0 else 2)/B(N)) for i in range(N)] for j in range(N)])
    A=w*f
    return [[A[k,j] for k in range(N)] for j in range(460)]

def charges():
    ctx.prec=200
    h=B('5.4');z=B('5.46');a=B('.009')
    r=B('1.8')
    low=(35-29*(r+1/r)/2)/64;high=(35+29*(r+1/r)/2)/64
    assert low>B('.013') and high<B('1.081')
    Q=high**2/M
    assert Q<B('.00009') and Q*h<B(2)**(-11)
    assert h*(1+a)/(1-Q*h)<z
    assert z/(1-(-B(1)).exp())<12 and B('.5').exp()*(z/2)/(z/2).sin()<12
    assert -(3-B(1).exp()).log()+13*z.log()<24
    assert B(M).log()-2*low.log()+B.pi()<22
    assert Q*(3+2*(22-(1-a).log()+24))<a and 24*Q/(1-a)<B('.003')
    assert (12*Q/(1-a)).sqrt()<B('.034')
    assert B(M).sqrt()/low<10000
    scale=(2*B.pi()/h)**229
    interp=4*10000*scale/(r-1)/r**N
    assert interp<B('1e-21')
    # Sharpen Section 614 on a larger mesh circle for the scalar comparison.
    rho=h/M
    assert 12/((1-a)*M)<B('.0305')**2
    assert (12/(1-a)).sqrt()*12*z.exp()/(2*(1-a)*M)<B('.4')
    assert 1/(B('.034')-B('.0305'))<500
    assert B(M).log()-(1-a).log()+24<34
    delta=(B('1e-36')+68*(100*rho)**63/(1-100*rho))/B('.997')
    omit=B(M).sqrt()*B('.207')*((rho/B('.007'))**63+(B('.0305')/B('.040'))**270)/(1-rho/B('.007'))
    tube=3*B('1e9')*M*B(M).sqrt()*(B('1.187')/(B('.038')*B(M).sqrt()))**642*(2*B.pi()*4096/2450)**229
    assert (omit+200*delta)*scale+tube+interp<B('1e-15')
    print("PASS physical and interpolation charge <1e-15")
def classify(A):
    ctx.prec=175
    # Any subset of the coefficients can be absorbed into the pointwise charge.
    charges=[]
    for row in A:
        d=sum(abs(v)*i*i for i,v in enumerate(row))
        c=B('1e-15')
        while len(row)>1 and abs(row[-1])<B('1e-24'):c+=abs(row.pop())
        charges.append((d,c))
    found=[]
    neg=[[] for _ in A]
    def x(m):return (64*(B(M)/m).sqrt()-35)/29
    def scan(l,h,indices):
        # A leaf represents all odd m between l and h, inclusive.
        u=x(l);v=x(h)
        p=(u+v)/2
        twop=2*p
        half=(u-v)/2
        T=[B(1),p]
        for _ in range(2,max(len(A[k]) for k in indices)): T.append(twop*T[-1]-T[-2])
        unresolved=[]
        for k in indices:
            row=A[k];d,c=charges[k]
            val=sum(t*v for t,v in zip(T,row))
            charge=c+half*d
            rad=charge+B('1.40e-11')
            if k==446 and l==h==657869:
                assert val-charge>B('1.368e-11') and val+charge<B('1.370e-11')
                rad=charge+B('1.368e-11')
                found.append(l)
                print("PASS unique smallest absolute normalized value at T, k=216, m=657869")
            if val>rad:continue
            if val < -rad:
                if neg[k] and neg[k][-1][1]+2==l:neg[k][-1][1]=h
                else:neg[k].append([l,h])
            else:unresolved.append(k)
        if unresolved:
            assert l<h,(l,h,[(k,A[k][0]) for k in unresolved])
            z=l+2*((h-l)//4)
            scan(l,z,unresolved)
            scan(z+2,h,unresolved)
    scan(START,END-1,range(460))
    assert found==[657869]
    return neg

def checks():
    data=get()
    y,sig,rows=data
    R=B(2)**(-11)
    assert K==229 and len(y)==63 and sig.prec>=63 and len(rows)==2
    assert sum(abs(y[i])*R**i for i in range(63))<2
    assert sum(abs(sig[i])*(R*65536)**i for i in range(63))<2
    for row in rows:
        assert len(row)==270 and not len(row[0]) and row[1][0]>0
        assert sum(sum(abs(z[j])*(R*65536)**j for j in range(63))*B('.034')**i for i,z in enumerate(row))<1
    base=kernels()
    assert all(f.prec>K for f in base)
    charges()
    # Whole half-line after the last interpolation interval, including q=0.
    for j in range(6):
        lo=B(j)**2/(4096*M);hi=B(j+1)**2/(4096*M)
        fields=enclose(lo,hi,data,base,odd=True)
        assert len(fields)==2 and all(sign(k)*z[k]>B('.00005') for z in fields for k in range(230))
    print("PASS odd tail from",END+1,"oriented >4.99e-5")
    A=interpolate(data,base)
    assert len(A)==460 and all(len(v)==N for v in A)
    neg=classify(A)
    bad=[(k%230,row[0][0],row[0][1]) for k,row in enumerate(neg) if row]
    assert [k for k,row in enumerate(neg) if row]==[230+j for j in range(136,229,2)]
    assert all(len(row)<=1 for row in neg)
    assert min(bad,key=lambda z:z[1])==(178,35683,314081)
    assert bad[-1]==(228,38041,799819)
    assert all((bb<aa if k<178 else bb>aa) and dd>cc for (k,aa,cc),(_,bb,dd) in zip(bad,bad[1:]))
    assert max(i for _,i,j in bad)==49779 and min(j for _,i,j in bad)==75805
    assert sum((j-i)//2+1 for _,i,j in bad)==7984641
    print("PASS 47 odd center exceptions by degree, 7984641 odd site-degree pairs")
    print("k first last (odd sites inclusive)")
    for v in bad:print(*v)
    # Spot checks of the two smallest margins by the original interval solver.
    for m,k,sgn in [(657867,216,-1),(657869,216,1),(799819,228,-1),(799821,228,1)]:
        q=1/B(m)
        _,t=enclose(q,q,data,base,odd=True)
        assert sgn*sign(k)*t[k]>B('1.35e-11')
    print("PASS direct interval checks at four odd neighbors")
if __name__=='__main__':checks()
