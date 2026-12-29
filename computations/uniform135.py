"""Check margins for the all-order raw chart. See Effective135.tex.
The sole input on the first 4001 raw coefficients is the cap of spatial134.
"""
from flint import arb as b,acb,ctx
from pathlib import Path
assert __debug__
ctx.prec=222
def Q(x):return b(str(x))
def pos(x):return b(0,x.upper())
D=Q(.001548); R=Q(.02464)
L=-(1-D).log()
assert 2*D-L>R*R
# Scale in wide118: lower bound on X / sqrt(D), using the actual majorant.
assert Q(1.5608)*R/(D-R*R).sqrt()>Q(1.25)
assert 'PASS use the same three caps' in Path('spatial134.log').read_text()
n=4002
d=b(3)/n
assert d<Q(.00075) and 1/(1-d)<Q(1.001)
# Coefficient box at all new radii.
u=Q(1.2443)*d+Q(.0000001)
a=acb(Q(.957504)+pos(u),pos(u))
c=a.tanh(); r=(-4*a).exp()
s=a.sinh(); g=a.cosh(); h=a*g-s
p=2+c;q=2-c
v0=h-q*a*s; v1=-r*(h+p*a*s)
u0=a*s-q*h; u1=-r*(a*s+p*h)
det=2*c*h+(c*c-3)*a*s
X=Q(1.502).exp()
assert abs(a)<1 and abs(det)>Q(2.09)
assert abs(r)*X<Q(.102) and 1-abs(r)*Q(1.503).exp()>Q(.895)
assert abs(q)<Q(1.27) and abs(p)<Q(2.76)
assert 2*abs(c)+abs(q)*d<Q(1.503)
assert abs(p)+abs(q)*(1+d)<Q(4.03)
assert abs(v0)+abs(u0)+X*(abs(v1)+abs(u1))<Q(2.4)
def tensor(sign):
    f=[];y=[]
    for i,gamma in enumerate([1,1,2,6]):
        h=(s if i%2==0 else g)*a**i/gamma
        f.append(h if not i else h-f[-1])
        y.append((g if i%2==0 else s)*a**i/gamma)
    def mon(i,j):
        l=(y[i]+(c+2*sign)*f[i])*a**j/[1,1,2,6][j]
        if j:l-=f[i]*a**(j-1)/[1,1,2][j-1]
        return abs(l)
    return [mon(i,k-i) for k in [2,3] for i in range(k+1)]
hm,hp=tensor(-1),tensor(1)
v=[f+Q(.102)*g for f,g in zip(hm,hp)]
print("quadratic, cubic",*[f.upper().str(5) for f in v])
assert v[0]<Q(1.17) and v[1]<Q(.56) and v[2]<Q(1.17)
assert all(c<Q(.66) for c in v[3:])
den=Q(2.09)*Q(.895)
z=Q(1.502)
fq=((z/2).tan()+d/(z/2).cos())/den
fp=Q(4.03)/((1+(-z).exp())*(z/2).cos()*den)
assert fq<Q(.51) and fp<Q(2.43)
# m >= .499 (n-1)D, 0 < (n-1)D <= 3
assert (1-(-Q(.499)*3).exp())/3>Q(.25)
qodd=Q(2.002)*4/(den*4000*D)
podd=(Q(1.503)*4+Q(1.27)*Q(1.001)*3)/(den*4000*D)
assert qodd<Q(.70) and podd<Q(.86)
assert Q(2.94)*Q(1.17)<Q(3.5) and Q(2.94)*Q(.56)+Q(.7)*Q(2.4)<7
assert Q(2.94)*Q(.66)<2
rest=Q(1.55)*Q(1.102)+Q(1.18)*(Q(1.27)+Q(.102)*Q(2.76)+4*Q(1.102))
assert Q(2.94)*rest/24<2
print("PASS Cramer factors across the two parities")
t=Q(.113)
def H(t):return Q(3.5)*t*t+2*t**3+2*t**4/(1-t/4)
assert Q(.199)*Q(.70)/Q(1.25)<Q(.112)
assert Q(.199)*Q(.71)/Q(1.25)<Q(.114)
assert H(Q(.114))*(b(70)/71)**4002<b('1e-24')
assert 7*t+6*t*t+8*t**3/(1-t/4)+t**4/2/(1-t/4)**2<Q(.89)
assert Q(1.5608)+Q(3.205)*d<Q(1.564)
assert Q(.5)+Q(.962)*d<Q(.501)
assert Q(1.564)*Q(.70)/b(3).sqrt()*(1-Q(.70)**2/(3*Q(.999)))**(-Q(.501))<Q(.70)
print("PASS normalized 4001-prefix, separated nonlinear tail and composition")
# For K >= 270, M = 192 K, L = 24 K + 1.
k=b(270); M=192*k; L=24*k+1
r=Q(.699);u=Q(.0012);h=Q(.55)/(M-Q(.55))
D=(1-2*(1-u).log())/(1-2*h)
assert (r*r/L+h)*D*(h*D).exp()<u
assert 2*(r*r/L+h)*(h*D).exp()/((1-u)*(1-2*h))<Q(.0024)
assert r/(1-u).sqrt()<Q(.70)
assert Q(1.155)*(L/M).sqrt()/r<Q(.585)
assert Q(1.155)/b(21000).sqrt()/R<Q(.325)
assert Q(1.06)**2*Q(1.24).exp()*Q(3.92)*Q(1.03)<26
assert 2*26/(1-Q(.585))<126
assert Q(.55)<Q(2450)/4096
# Terminal comparison with 2001 at site n >= M.
assert Q(.199)*Q(.325)**2002<b('1e-975')
assert Q(1.155)**2*4002/(Q(.70)**2*21000)<1
assert Q(.585)*(1+b(1)/4002)**50<Q(.60)
bill=Q(.113)*Q(.585)**3902/Q(.40)
assert bill<b('1e-900')
assert 4*(bill+b('1e-975'))<b('1e-899')
assert b(9)**34*b('1e-899')<b('1e-850')
assert Q(.2)*21000*Q(.25)**2002<b('1e-1190')
assert 9*126*2*88008*Q(1.001)<b('3e8')
assert 9*126*2*b('1.5e10')*Q(1.001)<b('4e13')
print("PASS upper tube, large-terminal defect and transfer")
# (M/J)^33 for the stationary problem, M^2 for all projected cuts.
assert (M/2450)**33>M**2
assert b(1)+M/(11*k-34)<19
assert 2*Q(3.142)**2*b(1).exp()<54
assert 54*(192+1/k)/Q(.18)<57700
assert 24*Q(.585).log()+b(57700).log()<-Q(1.89)
# Huge common envelope even before making use of b>4e9.
assert 19*b('1e15')*(k+1)*(M/2450)**33<(Q(.62)*k).exp()
assert 34/k<Q(.62)
assert Q(1.84)/(1-Q(.18)/Q(.55))<Q(2.74)
rr=Q(.18)/M
assert Q(2.75)/(2*(1-rr))<Q(1.38)
assert Q(.18)**2/(192*19)**2*(Q(1.38)+1)<b('1e-7')
assert b('5e9')*(Q(.18)/(192*19))**270<b('1e-1000')
assert 2*(Q(1.38)+Q(.001))/(1-rr/(1-rr))<Q(2.8)
assert 2*19*b('1e15')*(k+1)*(M/2450)**33*(24*k*Q(.585).log()).exp()<b('1e-1100')
print("PASS all K >= 270 including every signed cut and the predicted position")
