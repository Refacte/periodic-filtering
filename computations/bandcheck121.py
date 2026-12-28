"""Second grid for Theorem 190 and derivatives of the exact 641 chart.
Run in the edition directory with python-flint and assertions enabled."""
from familycheck120 import get, kernels, value, B, ctx
from flint import arb_mat
from pathlib import Path
if not __debug__:raise RuntimeError("enable assertions")
ctx.threads=1
M,n=13100,148

def grid():
    data=get()
    base=kernels()
    ctx.prec=245
    assert B("1.88094")<data[1][0]<B("1.88095")
    width,center=data[2]
    a=(center[1][0]/width[1][0]).atanh()
    b=a.sinh()
    g=a.cosh()
    ell=center[1][0]
    r=(-4*a).exp()
    F=a*(2*a).cosh()/b-g
    C=a*a*(3*a).cosh()/(2*b*b)
    G=a*a*(3*a).sinh()/(2*b*b)-g*F/b
    v=(1-r)*(a*g+(2+b/g)*a*b-b)-4*a*b
    e=(1-r)*(C+(2+b/g)*G-F)-4*G
    assert v< -1
    gamma=-ell**2*e/v
    assert abs(gamma-B('.22104913288491'))<B('1e-14')
    assert width[2][0].is_zero() and center[2][0].overlaps(gamma)
    print("PASS hyperbolic triple-angle evaluation of gamma and positive sigma at zero")
    from familycheck120 import sign
    assert [sign(i) for i in range(230)]==[1]+[(-1)**(1+i//2) for i in range(1,230)]
    c=[(B(k)/n).cos_pi() for k in range(2*n)]
    f=arb_mat([value((35+29*c[i])/64,data,base) for i in range(n+1)])
    w=arb_mat([[c[(i*j)%(2*n)]*(4/B(2*n))/(1+(j==0 or j==n))/(1+(i==0 or i==n)) for i in range(n+1)] for j in range(n+1)])
    A=w*f
    return [[A[k,j] for k in range(n+1)] for j in range(460)]

def der(c):
    d=[B(0)]*(len(c)+1)
    for j in range(len(c)-1,0,-1):
        d[j-1]=d[j+1]+2*j*c[j]
    d[0]/=2
    return d[:-2]

def at(c,x):
    t0,t1=B(1),x
    y=c[0]
    for a in c[1:]:
        y+=a*t1
        t0,t1=t1,2*x*t1-t0
    return y

def certify(A):
    ctx.prec=320
    # The retained-value error bound is used only at the real nodes.
    # The analytic majorant can be used directly on the exact finite chart.
    r=B("1.8")
    H=(2*B.pi()/B("5.4"))**229
    assert B(".207")/(1-2**(-11)/B(".007"))<1
    assert (12/B(".991")).sqrt()/B(".040")<110
    W=110*H
    E=B("1e-15")
    def tail(j):
        i=n+1
        t=(B(i+1)/i)**(2*j)/r
        assert t<1
        return 4*W*i**(2*j)*r**(-i)/(1-t)
    debit=tail(2)+2*E*sum(i**4 for i in range(1,n+1))
    assert debit<B(".000030")
    assert tail(0)+2*E*n+B("3.02e-113")<B("3e-13")
    # Verify claimed boundary witnesses from the first certificate.
    bounds=Path("familycheck120.log").read_text().splitlines()[5:52]
    bands=[tuple(map(int,w.split())) for w in bounds]
    assert [k for k,l,h in bands]==list(range(136,229,2))
    assert all(l%2==h%2==1 and 13100<l<h<1490486 for k,l,h in bands)
    assert min(bands,key=lambda b:b[1])==(178,35683,314081)
    assert bands[-1]==(228,38041,799819)
    assert all((l>L if k<178 else l<L) and h<H for (k,l,h),(_,L,H) in zip(bands,bands[1:]))
    assert max(l for k,l,h in bands)==49779 and min(h for k,l,h in bands)==75805
    assert sum(1+(h-l)//2 for k,l,h in bands)==7984641
    assert len(A)==460 and all(len(c)==n+1 for c in A)
    print("PASS 149 Lobatto nodes and 460 oriented rows")
    # The finite-chart error relative to the analytic interpolant of retained data
    # can be charged pointwise before interpolation, avoiding the factor 2n.
    eps=tail(0)+E+B("3.02e-113")
    assert eps<B("1.01e-15")
    dmin=B(".0001")
    assert B(64)/29*(B(M)/1490489).sqrt()/1490489>B("1e-7")
    assert dmin*B("1e-7")**2 > 4*B("3.02e-113")
    for j,c in enumerate(A):
        d=der(der(c))
        assert (1 if j%230 else -1)*d[0]-sum(map(abs,d[1:]))>dmin+debit,j
    print("PASS exact 641 chart on 3/32 <= u <= 1, second x derivative >1e-4 for positive degrees, < -1e-4 for constants")
    print("PASS physical odd triples on the same interval preserve strict curvature")
    def xpos(m):
        return (64*(B(M)/m).sqrt()-35)/29
    # Test bands directly at all four integer neighbors.
    limit=B('1.40e-11')
    visited=set()
    for k,l,h in bands:
        j=k+230
        visited.add(j)
        for m,s in [(l-2,1),(l,-1),(h,-1),(h+2,1)]:
            v=s*at(A[j],xpos(m))
            if (k,m)==(216,657869):
                assert v-eps>B('1.368e-11') and v+eps<B('1.370e-11')
                assert at(A[j],xpos(m+2))-eps>limit
            else:
                assert v-eps>limit,(k,m,v)
    assert len(visited)==47
    print("PASS 188 endpoint tests, 94 simple roots of the exact finite chart, unique smallest absolute value and next site")
    # The remaining rows have a uniform positive margin by sampling in x and a Lipschitz allowance.
    for j,c in enumerate(A):
        if j in visited: continue
        L=sum(map(abs,der(c)))
        def positive(x,d):
            if at(c,x)>L*d+B('3e-6')+eps:return
            assert d>2**-20,(j,x)
            positive(x-d/2,d/2)
            positive(x+d/2,d/2)
        positive(B(0),B(1))
    print("PASS other 413 rows >3e-6, all bands and 7984641 exceptional pairs reproduced")
if __name__=="__main__":certify(grid())

