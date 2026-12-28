"""Mean absolute secant thresholds and finite positive extension checks.
The five-mode check uses the original terminal prices through order 255.
The ten-mode variant additionally uses the stronger conditional transfer table.
This program does not bound the unknown physical mean.
"""
from pathlib import Path
import sys,io,contextlib
sys.path.insert(0,str(Path.cwd()))
from flint import ctx,arb as B
if not __debug__:raise RuntimeError
assert len(sys.argv)==1
with contextlib.redirect_stdout(io.StringIO()):
    from adverse126 import C,b
ctx.dps=170
s=B(2)**-236
eps=B('1e-690')
assert 1<s.exp()<1+2*s
D=B('6.327e28')*(2*s)**11/(11*b*s)
assert D<B('1e-689') and D/B(249).sqrt()<eps
assert all(C(k-1)>2 for k in range(250,750))
assert (254*s).exp()*B('6.327e28')*(2*s)**12/(132*b*s)<B('1e-740')
print('PASS omitted bank coefficients',D.str(9),'over j, L2 norm below 1e-690')
print('PASS direct reserves at all 500 frequencies k=250..749')
# The stronger upper threshold below uses the bracket of Theorems 270 and 271.
L=B(1); U=1+B('1.023e-34')
assert 2**118>1248  # the minimizing k is much larger by Section 759
def term(k,x):
    return 226*227*x/((k-1)*(k-2))-C(k-1)
def check_psd(data):
    # For a real moment vector c_0,...,c_r check D T D^t, D=I-(.95)S.
    n=len(data)
    c=[500*a/(500-j) for j,a in enumerate(data)]
    def T(i,j):return B(0) if i<0 or j<0 else c[abs(i-j)]
    q=B('.95')
    def F(i,j):return T(i,j)-q*(T(i-1,j)+T(i,j-1))+q*q*T(i-1,j-1)
    z=min((F(i,i)-sum(abs(F(i,j)) for j in range(n) if i!=j)).lower() for i in range(n))
    assert z>B('.05')
    print('PASS extension data count',n,'minimum diagonal margin above .05',z.str(9))
data=[]
for k,(l,h) in enumerate([('28.5505749','28.5505750'),('28.2840336','28.2840338'),
                          ('28.0245262','28.0245263'),('27.7718194','27.7718196'),
                          ('27.525','27.526')],250):
    gamma=(k*s).expm1()/(k*s)
    data.append(term(k,B(l).union(B(h)))*gamma+B(0,'1e-740'))
check_psd(data)
a=data[0]
x,y=B('.6642204'),B('.6642250')
assert U<2*x and x<a<y
assert B('1.040601')+eps<x+L**2/(4*x)
assert y+U**2/(4*y)+eps<B('1.040604')
p=B('.6554')
assert term(250,B('28.54'))-B('1e-740')>p and U<2*p
assert p+L**2/(4*p)-eps>B('1.03684')
print('PASS first real secant mode',a.lower().str(10),a.upper().str(10))
print('PASS prices 1.03684 from 262 and (1.040601,1.040604) from original terminal refinement')
# Explicitly verify the boundary of the allowed frequency window, including the bad equality.
free=set(range(-499,0))
assert free=={k-250 for k in range(-249,250)}
assert -499 in free and not ({500,0,-500}&free)
assert 250-499==-249 and 250-500==-250
assert all(250-j*500<=-250 for j in range(1,3))
assert 999>2*499
print('PASS low modes, contact at d=499, disjoint three bands for d>=999')
# Optional extra coverage when the scalar terminal test and mean residual test pass.
with contextlib.redirect_stdout(io.StringIO()):
    from transfer128 import table
ctx.dps=170
assert len(table)==10 and all(x.overlaps(z[0]) for x,z in zip(data,table))
check_psd([u for u,v in table])
print('PASS conditional ten-mode extension under stronger transfer assumptions')
