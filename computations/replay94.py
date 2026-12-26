import json
from pathlib import Path
from hashlib import sha256
from fractions import Fraction
src=Path('finite93.py').read_bytes()
assert sha256(src).hexdigest()=='ae7bcb5bc8af6c86c52b65c0c7f8d8adf2b5665cfa20ecbcbafdd295c2786809'
s=src.decode().replace('\r\n','\n')
centers={
 (24,'split'):1147480389338577334714376309349389898,
 (25,'split'):1147479469252663123396266877572245773,
 (24,'prescribed'):1147480582303981775309966302748744583,
 (24,'free'):1147480240094461954017219219541375982,
 (25,'prescribed'):1147479363590966375882967625779946981,
 (25,'free'):1147479550979231175399080042687545897}
s=s[:s.index('@lru_cache')]+'''
@lru_cache(maxsize=50000)
def em(x):
    need(0<=x<=2*S)
    G=S*10**20
    a=total=G
    for k in range(1,131):
        a=a*x//(k*S)
        total+=a
    need(2**132*G<factorial(131))
    return S*G//total
def expneg(x):
    return I(em(x.h)-2,em(x.l)+2)
'''+s[s.index('def threshold'):]
for old,new in [
 ('cost=F(R(1))-2*(F(v)-F(u))',
  'cost=self.A+self.B/2+self.c/self.L*(1-self.r)-(v-u)*(2*self.A+self.B*(u+v+2/self.L))'),
 ('left=R(1,2)-(v-u)*(2-v-u)','left=R(1,2)-(1-u)**2+(1-v)**2'),
 ('right=R(1,2)-(v-u)*(u+v)','right=R(1,2)-v**2+u**2'),
 ('lt(D*budget,defect**2','ds.append((Fraction((D*budget).h,(defect**2).l),N,B)); lt(D*budget,defect**2'),
 ('lt(loss,p[N]/5','ls.append(Fraction(loss.h,p[N].l)); lt(loss,p[N]/5'),
 ('lt(D,p[N+1]', 'rs.append(Fraction(D.h,p[N+1].l)); lt(D,p[N+1]'),
 ('lt(sec+3*', 'ss.append(sec.h); lt(sec+3*'),
 ("if k!='tie':l=", "if k!='tie':need(center==centers[n,k]);l=")]:
    assert s.count(old)==1
    s=s.replace(old,new)
ds=[];ls=[];rs=[];ss=[]
__file__=str(Path('finite93.py').resolve())
__name__='audit'
exec(compile(s,'audit','exec'))
main()
need(max(ds)[0]<Fraction(78,100) and max(ds)[1:]==(25,22))
need(max(ls)<Fraction(1234,10**8))
need(max(rs)<Fraction(6102,10**17))
need(max(ss)*10**32 < -252006*S)
print('PASS alternate arithmetic, rates, determinant, loss, radius, secants')
