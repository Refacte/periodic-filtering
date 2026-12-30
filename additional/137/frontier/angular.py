"""Refine the conditional cost calculation of Section 1009 without running any physical paths.
Pass the path to the computations folder of the public v4.0.0 release as the sole argument.
"""
import sys,os,hashlib,json
from pathlib import Path
from math import factorial,isqrt
from fractions import Fraction as F
from flint import arb as B,ctx
assert __debug__ and len(sys.argv)==2
here=Path(__file__).resolve().parent
root=Path(sys.argv[1]).resolve()
assert hashlib.sha256((root.parent/'SHA256SUMS').read_bytes()).hexdigest()=='46b6793bc7452f500da409f6feef7ab78beb05487b1136eb3a521e68d1dcb38f'
files={s.split("  ",1)[1]:s[:64] for s in (root.parent/'SHA256SUMS').read_text().splitlines()}
for f in [root/'docket134.py',root/'circle134/runs.jsonl',root/'native125.py',root/'native125.log',*root.glob('*.py'),*(root/'circle134').iterdir()]:
    assert hashlib.sha256(f.read_bytes()).hexdigest()==files['computations/'+f.relative_to(root).as_posix()]
sys.path.insert(0,str(root))
from docket134 import read
d=read(root/'circle134',489,2351)
assert sorted(d)==list(range(245))
os.chdir(root)
from native125 import critical
critical()
from infinity100 import H,H0
ctx.prec=350
h0=B('.0205')
T11=H[0]/H0
assert T11.prec>=32
u=sum(abs(T11[t])*h0**(t-2) for t in range(3,32))+B('1e16')*(5*h0)**32/(1-5*h0)/h0**2
assert abs(T11[2])<B('1.50001') and u<B('.025')
print('Upper left Taylor majorant',abs(T11[2]).str(9),u.str(10))

def arb(t):return B(t.numerator)/t.denominator
def up(t):return -(-t.numerator//t.denominator)
J,M=2450,21000
a=F(59,10**7)
x=F('.02')*a+F('4e-11')
h=F('.013')*a+F('.0001')/J
y=x+F('2.23')*h
b=F('1.24')*a
A=(F('4.4')+F('41.4')*F('1.002'))*b*b/(2*(F('.05')-b))
delta=F('8.66e-6')
assert (F('.48')*b+F('1.1')*(A+F('22.5')*F('1.002')*x+F('4.6')*y+F('1.4')*h))/F('.99')<delta
assert F('1.1')*(F('20.9')*b+F('22.5')*x)<F('.0002')
assert (32+M*a)*a/(1-a) < F('.000192')
assert a/(1-a)<F('6e-6') and (M+32)*F('6e-6')<F('.13')
assert F('1.086')/F('.9998')<F('1.087')
assert F('2.86')+F('.01')*2048*a+3000*(2048*a)**2<F('3.30')
assert 58733+2048*a*29268<59087
assert F('1.347')+F('.0205')*(F('.148')+F('.502')/100)+F('1e-89')<F('1.351')
S=10**24
D=up(S*delta)
lo=up(S*F('.0035'))+D
hi=up(S*F('.023'))+D
unit=up(S*F('1.087'))
def transport(cosfloor):
    # All divisions rounded outwards. Upper bound only on the regular forcing part.
    v=w=0
    for j in range(M-1,J-1,-1):
        g=10**14-96*10**8+295*j*cosfloor-720*(j+32)**2
        den=(j-32)*g
        assert g>0 and den*205**2>10**22
        z=(S*10**14+den-1)//den
        r=isqrt(z)+1
        assert r*r>=z and r<=20500000000
        q11=150001000+((2500000*r+20500000000-1)//20500000000)
        p=S+D+(q11*z+10**8-1)//10**8
        q=D+(722*z+999)//1000
        v,w=unit+(p*v+q*w+S-1)//S,unit+(lo*v+hi*w+S-1)//S
    assert 100*w<=v and v<294000*S
    R=up(77000000*F('3.30')+59087*F('1.351')*F(v,S)+1)
    assert R<23900000000
    return R
k=370
W=(2*B.pi()**2)**k/(factorial(k-1)*B('4503063780.4878928094','1e-8'))
gain=W/arb(a)**k
def mx(s):
    t=s.split('[')[1].strip(']').split('+/-')
    return F(t[0])+F(t[1])
out=[]
prices=[]
for i in range(245):
    c=999999 if i==0 else -500001 if i==163 else int((10**6*(B(2)*B.pi()*i/489).cos()).floor().unique_fmpz())
    assert arb(F(c,10**6)) < (B(2)*B.pi()*i/489).cos()
    f=next((root/'circle134').glob('node-'+str(i)+'-*.txt'))
    lines=f.read_text('ascii').splitlines()
    T,R,H=map(mx,lines[5:8])
    assert d[i][2]==23900000000*R+11500000*T+4*H
    price=transport(c)
    prices.append((i,c,price))
    out.append(((1 if i==0 else 2)*(price*R+11500000*T+4*H),i,price))
price_text=''.join(f'{i},{c},{v}\n' for i,c,v in prices)
if os.getenv('PRICE_EMIT')=='yes':(here/'prices.csv').write_bytes(price_text.encode())
else:assert (here/'prices.csv').read_text()==price_text
assert min(p[2] for p in prices)==20481600224 and max(p[2] for p in prices)==22968735549
out.sort(key=lambda row:(-row[0],row[1]))
def cost(n):return arb(sum((x[0] for x in out[n:]),F(0))/489)*gain
print('pointwise price coefficients',min(x[2] for x in out),max(x[2] for x in out))
print('all old positions, improved charge',cost(0).str(12))
for floor in ['6.64','6.54','6.74']:
    limit=F(floor)-F('.013')-F('.01')-F('.047')*F('1.000001')*F(349,373)
    n=next(m for m in range(245) if cost(m)<arb(limit))
    assert cost(n-1)>arb(limit)
    print('center',floor,'sufficient count',n,'remaining charge',cost(n).str(14),'previous',cost(n-1).str(14))
    if floor=='6.64':
        assert n==159 and cost(n)<B('6.55535') and cost(n-1)>B('6.64605')
        assert cost(0)>B(25) and cost(0)<B('25.388')
        print('previous without replacement or other charges',cost(n-1).str(12))
        print('new order',*[row[1] for row in out[:n]])
print('PASS conditional estimates. No replacement data or new physical sign.')
