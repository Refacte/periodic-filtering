"""Signed inward dilation of the eleven-term rational part. No unknown Fourier data.
Independent root certification by Rouche on ten explicit disks per parity."""
from flint import ctx,arb as F,acb as Z
from math import comb,perm
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()):
    from adverse126 import co,K,b,C,geo
if not __debug__:raise RuntimeError
ctx.dps=95
corners=[('-232.66674','63.59029'),('-168.18502','171.05758'),
         ('-60.03578','225.90519'),('55.95185','212.15131'),('138.73607','135.06692')]
def poly(lead,terms):
    v=[lead]
    for i,w in enumerate(terms):
        v=[l-i*r for l,r in zip([0]+v,v+[0])]
        v[0]+=w
    return v
def shift(a,z):
    return [sum(w*comb(i,j)*z**(i-j) for i,w in enumerate(a) if i>=j)
        for j in range(len(a))]
def bound(P,r):return sum(abs(c)*r**j for j,c in enumerate(P))
def ro(p,q,z,r):
    H=shift(p,z)
    assert abs(H[0])+r**2*bound(H[2:],r)<r*abs(H[1])
    nu=bound(shift(q,z),r)
    den=abs(H[1])-r*bound([j*H[j] for j in range(2,11)],r)
    assert den>0
    return nu/den
for M in [249,250]:
    c=F(1) if M==249 else 1+2*K/b
    terms=[v[M%2] for v in co]
    p=poly(c,terms)
    q=poly(1,[0]*10)
    for m in [M,320,1050]:
        assert sum(y*m**j for j,y in enumerate(q))==perm(m,10)
        assert (sum(y*m**j for j,y in enumerate(p))/perm(m,10)).overlaps(C(m)+geo(m))
    r=F('.02')
    centers=[Z(F(x),F(y)*l) for x,y in corners for l in (-1,1)]
    assert all(abs(a-b)>2*r for i,a in enumerate(centers) for b in centers[i+1:])
    residue=F(0); var=F(0); strip=F(0)
    width=F('.5')
    for z in centers:
        h=ro(p,q,z,r)
        decay=M-z.real-r
        assert decay>110
        lam=decay*width.cos()-(abs(z.imag)+r)*width.sin()
        assert lam>30
        residue+=h; var+=h/decay; strip+=h/lam
    print('certified',M,'residues, variation, strip upper',*[v.upper().str(10) for v in (residue,var,strip)])
    assert residue<650 and var<F('1.70') and strip<4
    assert c+sum(t/perm(M,j) for j,t in enumerate(terms,1))<24
    assert 0<geo(M)<F('1.07e-7')
for power in [6,12,18,30,60,100]:
    eps=F(10)**(-power)
    h=F.pi()/(1+24/eps).log()
    l=int(((1950/eps).log()/h).ceil().unique_fmpz())
    u=int((((F(18)/eps).log()/110).log()/h).ceil().unique_fmpz())
    low=650*(-l*h).exp()
    hi=F(650)/110*(-110*(u*h).exp()).exp()
    strip=8/(F.pi()/h).expm1()
    assert 110*(u*h).exp()>1 and low+hi+strip<eps
    print('absolute 1e-'+str(power),'terms',l+u+1,'-l',-l,'u',u,'step',h.str(9))
