"""Check the transfer, secant prefix and conditional Fourier readout, no path generation.
Run from the package root. Optional argument DIR reads all 215 residual127.py logs.
arg128.py supplies the separate terminal replay needed for the stronger estimates.
"""
import csv,hashlib,contextlib,io,sys
from pathlib import Path
from math import factorial
from flint import arb as B,acb as C,ctx
if not __debug__:raise RuntimeError("assertions required")
sys.path.insert(0,str(Path.cwd()))
assert len(sys.argv)<=2
assert hashlib.sha256(Path('positions124.csv').read_bytes()).hexdigest()=='4efe5e76e84709bc9b84e636bfa11264264fb8ca9408ad8c49eb717363e0de9c'
ctx.dps=1430
rows=list(csv.reader(Path('positions124.csv').read_text().splitlines()))[1:]
assert len(rows)==215
Y=[]
for i,row in enumerate(rows):
    j,a,x,b,t=map(int,row)
    assert i==j
    Y.append(C(B(a)*B(2)**x,B(b)*B(2)**t))
    assert Y[-1].is_exact()
assert Y[0].imag==0
def residuals(root):
    raw=[];fold=[]
    for i,y in enumerate(Y):
        lines=(root/f'pilot{i}v127.txt').read_text(encoding='utf-8-sig').splitlines()
        assert len(lines)==5 and lines[0].startswith('proposal 144 fold ')
        assert lines[1].startswith('position matches ')
        j,a,x,b,t=map(int,lines[1].split()[2:])
        assert i==j and C(B(a)*B(2)**x,B(b)*B(2)**t)==y
        for line,prefix,dst in [(lines[2],'incoming',raw),(lines[3],'fold',fold)]:
            label=prefix+' upper bound '
            assert line.startswith(label)
            value=B(line[len(label):])
            assert value.is_finite() and value>=0
            dst.append(value.upper())
        assert lines[4]==f'PASS stricter final residual at node {i}'
    def average(v):return (2*sum(v)-v[0])/429
    for v,title in [(raw,'incoming'),(fold,'fold')]:
        i=v.index(max(v))
        print('215 logs',title,'peak at',i,'bound',v[i].str(11),'mean bound',average(v).str(11))
    assert max(raw)<B('1e-1148') and max(fold)<B('1e-1138')
    print('PASS residual and proposal tests for 262')
    assert max(raw)<B('1e-1160') and max(fold)<B('1e-1160')
    print('PASS stronger residual tests through 256')
    assert max(raw)<B('1e-1171') and max(fold)<B('1e-1171')
    print('PASS conditional peak test through 260')
    if average(raw)<B('1.68e-1173'):print('PASS conditional mean test through 261')
    else:print('Mean test for 261 exceeds its allowance')
    return average(raw),average(fold)
measured=residuals(Path(sys.argv[1])) if len(sys.argv)>1 else None
ctx.dps=95
M,J=21000,2450
r=B('6381510e-12')
# Use the nonnegative transpose to price all incoming sources, then the two terminal entries.
delta=B('9.4e-6')
l,u,acc=B(1),B(0),B(0)
for j in range(J,M):
    t=(j+32)*r/(1-r)
    # Overestimate E(t) by the first three coefficients plus a geometric series.
    E=1+t/2+t*t/(6*(1-t/4))
    b=1/((j-32)*(2-E))
    assert t<1 and 0<b<B('.0205')**2
    p,q=1+B('1.526')*b+delta,B('.722')*b+delta
    v,w=B('.0035')+delta,B('.023')+delta
    assert 2>p+q>v+w>0 and p>v
    acc+=B('1.087')*(l+u)
    l,u=l*p+u*v,l*q+u*w
T=4*(l+u)
print('transpose regular and terminal',acc.str(11),T.str(11))
assert acc<294000 and T<143
assert 2*B('.004')+B('.1')*B('1.087')<B('1.087')
assert B('1.086')/B('.9998')<B('1.087')
main=B(77000000)*B('3.38')+59120*B('1.359')*294000
last=B(59120)*B('1.359')*143
defect=B('1.4e10')*(B('1e-76')+B(2)**(-229)*10**12+B('1e-57')+16*10**15*B('6e-69'))
assert defect<B('2e-42')
assert 78000000*defect/(1-defect)+14000000000*B(2)**(-229)<B('1e-30')
assert main*B('1e-10')+B('3.94')+B('2e-30')<B('6.33')
assert main+1<B('2.39e10') and last+1<B('1.15e7')
def price(R,F,T):return B('2.39e10')*R+4*F+B('1.15e7')*T
a0,a1,a2=B('1.151e-1143'),B('2.4e-1161'),B('4.05e-1163')
assert price(B('1e-1160'),B('1e-1160'),B('1e-1150'))<a0
assert price(B('1e-1171'),B('1e-1171'),B('3e-1172'))<a1
assert price(B('1.68e-1173'),B('1e-1171'),B('3e-1172'))<a2
if measured:
    empirical=price(*measured,B('3e-1172'))
    print('upper mean stripped charge with scalar replay',empirical.str(11))
print('PASS 262 initial scaling, split residual prices, conditional charge tests')
# Simpler intermediate disk of radius 1.08, with the majorants of ReachReview124 Parts 3.1 and 3.2.
g=B('1.08'); x=g/4096
t=(M+32)*x/(1-x)
assert B.pi()<t<2*B.pi() and -t.sin()>B('.67')
sj=B('.02382');sm=B('.0199')
for j,y in [(J,sj),(M,sm)]:
    t=(j+32)*x/(1-x)
    assert t/(j-32)<(1-(-t).exp())*y**2 and t/(j-32)<B('.67')*y**2
d=B('.00034')
p=B('.02')*x+B('.001')/J
q=B('.052')*x+B('.001')/J
h=B('.013')*x+B('.0001')/J
L=(B('4.4')+B('41.4')*B('1.002'))*d*d/(2*(B('.05')-d))
V=B('22.5')*B('1.002')*p+B('4.6')*q+B('1.4')*h
assert B('1.1')*(B('20.9')*d+B('22.5')*p)<B('.01')
assert (B('.48')*d+B('1.1')*(L+V))/B('.99')<B('1.75')*x+B('.05')/J
G=(1+B('2.4')*B('.0239')**2+B('1.75')*x+B('.05')/J)**(M-J)
H=3*G*(B('.6')*(sm/B('.026'))**642+2*(M-J)*200000*(B('.024')/B('.038'))**642)
c=3*(H+B('.22')*(sj/B('.040'))**270+B('.207')*(x/B('.007'))**63/(1-x/B('.007')))
v=(g/2)**230/(1-g/2)
assert G<B('8.17e14') and H<B('4.2e-60') and c<B('1.3e-59')
rate=2*(100*x)**63/(1-100*x)
assert 10**6*rate/(B('.001')-rate)<B('1e-86')
assert 3000*(B('3.5e-48')*3000*(g/2)**230+1000*(g/4)**230/(1-g/4))<B('1e-86')
o=B('1.8e-67')*g**229+B('2e-86')
term=B('4e-66')*g**229+10*v+c
fold=B('4e-66')*g**229+10**6*v+B('1e-86')
mx=max(o,term,fold)
assert B('1.4e10')*(B('1e-76')+v*10**12+B('1e-57')+B('1.6e-20'))<B('1e-9')
assert B('.501')*B('1.4e10')*(v+B('1e-9')/(1-B('1e-9')))<8
cap=77000000*o+88000*term+B('4.008')*fold+8*mx
assert mx*B('1.5e10')<B('1e-37') and cap<B('6.43e-52')
print('PASS radius 1.08 with unsplit terminal chart, cap',cap.str(9))
# Read the full position without subtracting and adding the held polynomial.
ctx.dps=1430
N=429
r=B('6381510e-12')
H=[]
for i,y in enumerate(Y):
    w=C(B(2*i)/N).exp_pi_i()
    z=w*r
    H.append((w.conjugate(),-y*(1-z).log()/(2*z)))
poly=B(4096)**62*r**N/(1-r**N)
assert poly<B('1e-2004')
# Full signed centers and the three separate costs.
A=2*B.pi()**2
d=B('4503063780.4878928094','1e-8')
orig=[('28.55057','.000000358','8.27e1122','28.54'),
      ('28.28403','.000117','1.031e1127','28.28'),
      ('28.02452','.03805','1.281e1131','27.98'),
      ('27.77181','12.765','1.584e1135','14.90')]
X={}
for n in range(229,263):
    k=n-1
    assert k<429 and 320-k-33>=26 and (320-k-33)*(J-10)>10*J and k+1<312
    assert 2*(k+1)*B('1.5e10')/B('.81')<10**13
    h0=(H[0][1].real+2*sum((a**k*x).real for a,x in H[1:]))/N
    lo=B('.15060864')/(n*B(n).sqrt()*B('.20290')**n)
    hi=B('.15443108733')/(n*B(n).sqrt()*B('.202895118378028313')**n)
    fac=A**k/(factorial(k-3)*226*227*d)
    X0=fac*(lo.union(hi)+(-1)**k*h0/r**k+B(0,poly))
    amp=fac/r**k
    def fixed(radius,ceiling,add):
        eta=(B(M)/J)**(k+add)*10**9*M*(B('1.156')/(B('.0259')*B(M).sqrt()))**2002
        assert 9*eta<B('1e-56') and 18*eta*10**13<B('1e-600')
        cutoff=eta*18*(k+1)*88008/B('.81')
        alias=B(ceiling)/B(radius)**k/((B(radius)/(4096*r))**N-1)
        return fac*4096**k*(cutoff+alias)
    if 251<=n<=254:
        p,c,b,y=map(B,orig[n-251])
        assert X0>p and fixed(1,'2e-55',33)<c and amp<b and p-c-b*B('6.33e-1137')>y
        print('PASS independent 262 table row',n)
    if n==255:assert fixed(1,'2e-55',33)>5390
    if n<=256:
        fee=fixed('1.033','1e-55',5)+amp*a0
        low=X0-fee
        high=X0+fee
        if n==229:assert high<B('-4.30')
        elif n==230:assert low>B('16.88')
        else:assert low>B('24.52')
        if 248<=n<=256:
            left,right=[('29.3948986','29.3948990'),('29.1057470','29.1057473'),
                        ('28.8243946','28.8243948'),('28.5505749','28.5505750'),
                        ('28.2840336','28.2840338'),('28.0245262','28.0245263'),
                        ('27.7718194','27.7718196'),('27.525','27.526'),('24.52','30.05')][n-248]
            assert low>B(left) and high<B(right)
        print('original terminal, conditional endpoints',n,low.lower().str(11),high.upper().str(11))
        if n==256:print('PASS direct position test for order 229 and all signs 230..256')
    if n<249:continue
    fc=fixed('1.08','1e-51',5)
    Z=X0+B(0,fc+amp*a1)
    if n<=260:assert Z>26
    X[n]=X0+B(0,fc+amp*a2)
    if n<=261:assert X[n]>B('.50')
    if n==261:
        refined=X0+B(0,fc+amp*B('3.429e-1163'))
        assert refined>B('4.4')
        print('sharper conditional 261 with charge <3.429e-1163',refined.lower().str(11),refined.upper().str(11))
    if n==262:
        assert fc>67 and X[n].contains(0) and k==261
        center262=X0
    print('conditional',n,'center',X0.str(11),'fixed',fc.str(6),'mean test lower',X[n].lower().str(9))
    if measured:
        z=X0+B(0,fc+amp*empirical)
        print('logs with terminal replay',n,z.lower().str(10),z.upper().str(10))
        if n<=260:assert z>26
        if n==261 and measured[0]<B('1.68e-1173'):assert z>B('.50')
print('PASS conditional signs and separate costs, 262 inconclusive')
with contextlib.redirect_stdout(io.StringIO()):
    from adverse126 import C as reserve
ctx.dps=160
s=B(2)**-236
assert (259*s).exp()*B('6.327e28')*(2*s)**12/(132*d*s)<B('1e-740')
# Even the original weaker 262 bounds obstruct the unmodeled square norm.
raw3=[]
for k,row in enumerate(orig[:3],250):
    lo=226*227*B(row[-1])/((k-1)*(k-2))-reserve(k-1)
    assert lo>B('.56')
    raw3.append(lo*250/k-B('1e-660'))
assert 250*s>B('1e-70')
assert sum(v*v for v in raw3)>B('1.065')**2
print('PASS unmodeled square obstruction at 250..252 from 262 alone')
def chord(n):
    k=n-1;m=k-1
    v=226*227*X[n]/(m*(m-1))-reserve(m)
    model=B('.7354')*B('.95')**(m-247)
    gamma=(k*s).expm1()/(k*s)
    z=(v-model)*gamma+B(0,'1e-740')
    r=v*gamma+B(0,'1e-740')
    print('finite secant',k,'unmodeled',r.str(9),'modeled',z.str(9))
    return r,z
table=[chord(n) for n in range(251,261)]
base,rem=[sum(e**2 for e in a) for a in zip(*table)]
assert B('2.925')<base<B('2.935') and rem<B('.000265')
assert B('.99986')**2+B('.000265')<1
assert B('1.981')**2<B('2.925')+1
assert B('2.935')+(1+B('1.023e-34'))**2<B('1.984')**2
print('PASS conditional squared prefixes, unmodeled and modeled',base.str(8),rem.str(8))
