"""Finite moment-cone separation and primal witnesses. See Cone126.tex."""
from adverse126 import B,ctx,perm,C,D,rho,loss,b,Path,re,comb,factorial,cache
if not __debug__:raise RuntimeError
# Earlier readings. Retain both endpoints independently. The first reading
# on each 'both' line is the finite interval v[n], in the same units as X.
d={}
for l in Path('signs122.log').read_text().splitlines():
    if l.startswith('both '):
        m=int(l.split()[1])-2
        X=B(re.findall(r'\[[^\]]+\]',l)[0])
        d[m]=X*(226*227)/(m*(m-1))-C(m)
assert set(d)==set(range(227,245))
for l in Path("native125.log").read_text().split("Fourier bound in units 1e-1120 6.33")[-1].splitlines():
    if re.match(r'^\d+ X ',l):
        m=int(l.split()[0])-2
        if 243<=m<=248:
            vals=[B(s) for s in re.findall(r"\[[^\]]+\]",l.split(" d ")[-1])]
            assert len(vals)==2
            v=vals[0].union(vals[1])
            if m in d:assert d[m].overlaps(v)
            d[m]=v
assert set(d)==set(range(227,249))
@cache
def U(m,k,prim):
    j=10+k+prim; m+=prim
    return (B(m)/11 if prim else 1)*B(10)**(30+k)*factorial(j)/b/perm(m,j+1)*(1-sum(comb(m,l)*B('.1')**l for l in range(j+1))/rho**m)
def vec(m,k,q,prim):
    j=228-m%2
    ns=list(range(j,249,2))+[m]
    return [(n-j)//2 for n in ns],[((d[n] if n<m else -C(m))+B(q)*U(n,k,prim))/loss(n,prim) for n in ns]
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def sep(J,v,x):
    # The trial center chooses a certificate. Test actual interval readings below.
    y=[w.mid() for w in v]
    w=[x**h for h in J];u=[h*a for a,h in zip(w,J)]
    ww=dot(w,w); uu=dot(u,u); h=dot(u,w); det=ww*uu-h*h
    g=(uu*dot(w,y)-h*dot(u,y))/det
    f=(ww*dot(u,y)-h*dot(w,y))/det
    c=[g*a+f*b-y0 for a,b,y0 in zip(w,u,y)]
    if not c[0]>0 or not c[-1]>0 or any(a.contains(0) for a in c):return None
    if sum(a*b<0 for a,b in zip(c,c[1:]))!=2:return None
    assert dot(c,w).contains(0) and dot(c,u).contains(0)
    return -dot(c,v)/dot(c,c).sqrt()
for prim,k,q,pos in [(0,0,'42.55',1091),(0,4,'1165',1063),
                     (1,0,'42.09',1082),(1,4,'882.6',1056)]:
    checked=[]
    for m in range(249,600):
        if D(m,prim)>B(q)*U(m,k,prim):continue
        J,v=vec(m,k,q,prim)
        a=pos
        z=sep(J,v,B(a)/1000)
        assert z is not None and z>B('1.00008'),(m,z)
        checked.append((m,a,z))
    assert B(q)*U(600,k,prim)<1
    if prim:
        assert B(q)*10**(30+k)*factorial(11+k)/(11*b*perm(600,11+k))<1
    if k==4 and not prim:assert all(v>B("1.0004") for m,a,v in checked)
    print('PASS uniform',prim,k,q,len(checked),'targets through',max(r[0] for r in checked))
    print('common center x 1000',pos)
    assert [m for m,a,z in checked]==list(range(249,249+len(checked)))
    j=281 if k==0 else 273
    bound=checked[j-249][2]
    assert all(z>bound for m,a,z in checked if j!=m)
    print('smallest ratio',j,bound.str(9))
# All other projected coefficients are set to zero. Even parity uses
# a positive atom on its own without the adverse background.
for prim,k,q,m,x,h in [
 (0,0,'42.60',281,'1.090668252','6.280058001'),
 (0,4,'1166',273,'1.062844818','17.437005645'),
 (1,0,'42.12',281,'1.082296901','6.743440774'),
 (1,4,'883.45',273,'1.056222562','18.923721562')]:
    xp,hp=('1.078','.0275') if prim else ('1.09','.0245')
    even=sum((d[i]/loss(i,prim)-B(hp)*B(xp)**((i-228)//2))**2 for i in range(228,249,2))
    J,v=vec(m,k,q,prim)
    cost=even+sum((y-B(h)*B(x)**a)**2 for y,a in zip(v,J))
    print('total projected cost squared',prim,k,q,m,cost.upper().str(10))
    assert cost<B('.9998')
