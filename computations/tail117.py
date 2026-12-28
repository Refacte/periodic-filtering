"""Independent checks for 151, 152, 157, 158 and direct tail certificates.
Run from the edition root with assertions and python-flint. Analytic jet data
are inputs. No unknown physical coefficient or grid value is supplied here.
"""
import re
from math import factorial, prod
from pathlib import Path
from flint import arb as R, ctx
if not __debug__: raise RuntimeError("Enable assertions")
ctx.prec=300
D=227*226
N=2048
C=R(".0485")
H=R(".056")
Rg=R(".202895118378028313")
pi=R.pi()
A=2*pi*pi
q=R(41)/1000
r=q.root(N)
# Start with the printed, rounded, inflated amplitude balls. Do not
# import the earlier derivative or grid checkers or the decimal fit.
def balls(line):return [R(s) for s in re.findall(r'\[[^]]+\]',line)]
K,L=balls(next(s for s in Path('endpoint111.log').read_text().splitlines() if 'K, L' in s))
b=L-K
assert b>4503063780
raw=[s for s in Path('multi115.log').read_text().splitlines() if s.startswith("J ")]
assert [int(s.split()[1]) for s in raw]==list(range(11))
beta=[[],[]]
for j,s in enumerate(raw):
    l,u=balls(s)
    for parity in (0,1):
        numerator=(((-1)**(j+1))*l+((-1)**(parity+1))*u)*A**j/(b*pi)
        if j==0:
            leading=1+(1-parity)*2*K/b
            assert numerator.overlaps(leading)
            numerator=leading
        assert numerator>0
        beta[parity].append(numerator)
def scale(a):return R((a+1)*(a+2))/D
def terms(a):return [z/prod(range(a+3-j,a+3)) for j,z in enumerate(beta[a%2])]
def U(a):return sum(terms(a))
def geo(a):
    n=a+4
    return A**(n-1)/(Rg**n*b*factorial(n-2)*R(n)**R("1.5"))
def v(a,c=C):return U(a)-c*geo(a)
def T(a,c=C):return scale(a)*a*abs(v(a,c))
def between(z,l,h):assert R(l)<z<R(h),(z,l,h)
for a,l,h in [(225,"2300.8854","2300.8870"),(226,"3403.6627","3403.6643"),
              (227,"5831.315","5832"),(306,"6127.716","6127.72")]:
    between(T(a),l,h)
for c in (C,H):
    assert v(225,c)<0 and v(226,c)>1
    assert max(T(225,c),T(226,c))<5544
    between(T(227,c),5544,5832)
    between(T(306,c),"6127.716","6127.72")
x=(225*U(225)+228*U(226))/(225*geo(225)+228*geo(226))
between(x,".0522038993",".0522039095")
for c in (x,R(".0522039044")):
    for a in (225,226):between(T(a,c),"3072.2886","3072.2902")
# Prove v>1 by the first correction and the geometric ratio after a=236.
assert all(row[1]>577 for row in beta)
assert 238*H*geo(236)<1 and A/(Rg*238)<R(".5")
assert all(v(a,H)>1 for a in range(226,236))
assert all(T(a,H)>R("6127.85") for a in range(228,1000) if a!=306)
assert 1000**3>D*6200
print('PASS 151, direct scan through degree 999 and cubic tail')
# Independent 152: brute force then the unit floor. Also test both
# parity starts of the falling-factorial jump inequality.
M=abs(v(225))
rc=(M/v(460)).root(235)
between(rc,'1.00368728','1.00368729')
rr=R('1.00368728')
assert rr**775>M
for a in range(226,1000):
    if a!=460:assert rr**(a-225)*v(a)>M
    assert prod(range(a-8,a+3))*v(a)>prod(range(217,228))*M
assert prod(range(992,1003))>prod(range(217,228))*M
print('PASS 152, unique competing order 464')
# Geometric table by direct factorial at each small index. Large
# indices have a vanishingly small geometric correction by the ratio.
assert geo(400)<R('1e-60')
def value(a):return v(a) if a<=400 else U(a)+R(0,'1e-60')
def margin(j):return scale(j)*abs(value(j))
def energy(a):return a*margin(a)
B=224381
between(energy(N),224381,224382)
assert all(energy(a)>energy(N) for a in range(N+1,2301))
assert 2301**3>224382*D
def Agrid(j):return r**j*(margin(j)-B*q/((N+j)*(1-q*q).sqrt())-R("1e-35"))
assert Agrid(225)>R("4.3477") and Agrid(226)>R("7.7404")
assert all(Agrid(j)>R("4.34") for j in range(225,N))
print('PASS 157, all 1823 one-sided budgets and hidden threshold')
# Remote coefficient envelope. Sharper derivative-only comparison
# by summing the squared extremizer and bounding the positive tail.
def Fsum(a,p):return scale(a)*(R(N)/a)**p
J=sum((a*Fsum(a,11))**2 for a in range(N,4*N+1))
rem=(N*scale(N))**2*N/(15*4**15)
assert (B-R("1e-30"))/(J+rem).sqrt()>R(".1143194280")
assert B/J.sqrt()<R(".1143194282")
assert R(".11")*(J+rem).sqrt()+1<B
assert R(".11")*N*scale(N)*(1+R(N)/15).sqrt()<216316
den=prod(range(2040,2051))
def contour(rho,E,Q,p,cap):
    assert rho>(1+R(1)/N)**p
    assert E/(b*rho**(N+2))<cap/2
    assert factorial(10)*Q/(b*den)<cap/2
contour(R("1.006"),5*10**13,17*10**37,11,R(".11"))
contour(R("1.10"),10**93,17*10**37,11,R(".11"))
print('PASS 158, derivative-only envelope threshold approximately',(B/(J+R(0,rem.upper())).sqrt()).str(10))
# Sharp amplitude of coefficient envelope by direct aliasing.
# On each parity branch a |U'(a)| <= (N/(N-7))*sum_j j term_j(N).
t=U(N)
between(t,"1.3381221","1.3381223")
for parity in (0,1):
    assert R(N)/(N-7)*sum(j*z/prod(range(N+3-j,N+3)) for j,z in enumerate(beta[parity]))<R(".5")
assert (N+1)*U(N+1)>N*t
print("PASS sharp hidden amplitude",t.str(12))
def alias(j,p):
    if p==0:
        # sum_{l>=1} q^l s_{j+lN+4} by differentiated geometric sums
        return scale(j)*q/(1-q)+R(N*(2*j+3))/D*q/(1-q)**2+R(N**2)/D*q*(1+q)/(1-q)**3
    assert p>=2
    # s*(N/a)^p decreases for a>0. Retain twelve aliases.
    part=sum(q**l*Fsum(j+l*N,p) for l in range(1,13))
    rem=q**13*Fsum(j+13*N,p)/(1-q)
    return part+R(0,rem.upper())
def tolerance(j,p,c):
    # Both signs of a possible geometric alias are covered.
    return r**j*(margin(j)+R(0,"1e-35")-c*alias(j,p))
for p,c,delta in [(0,R(1),R('3.81')),(4,t,R('4.44')),(11,t,R('4.49'))]:
    assert all(tolerance(j,p,c)>delta for j in range(225,N))
    print('PASS decay',p,'and signed tolerance',str(delta.str(5)))
assert all(tolerance(j,3,t)>R("4.34") for j in range(226,N))
lo=R("3.15495")
hi=R("3.15499")
assert tolerance(225,lo,t)<R("4.34")<tolerance(225,hi,t)
print('PASS unique critical exponent in (3.15495,3.15499), retained tolerance 4.34')
for rho,E in [("1.00155",7*10**10),("1.006",6*10**14),("1.10",2*10**94)]:
    contour(R(rho),E,21*10**38,R("3.156"),R("1.336"))
assert t>R("1.336")+R("1e-35")
print("PASS contour pairs including radius 1.00155 with Q up to 2.1e39")
# Existing leading-log derivative bound alone on a sufficiently wide
# collar can replace order-ten bounds. Keep the signed known corrections.
for delta,E in [(".0005",5*10**5),(".001",10**6),(".006",2*10**11)]:
    rho=1+R(delta)
    assert rho>1+R(1)/(N+3)
    def D0(a):return R(1000)/(a+2)+(a+3)*E/b/rho**(a+3)
    assert D0(N)<1
    def adverse(a):return D0(a)+U(a)-beta[a%2][0]
    j=225
    f=q*scale(N+j)
    debit=f*adverse(N+j)+(alias(j,0)-f)*adverse(2*N+j)
    assert r**j*(margin(j)-debit)>R("4.34")
    for j in range(226,N):
        a=N+j
        debit=alias(j,0)*(D0(a)-R(577)/(a+2))+R("1e-35")
        assert r**j*(margin(j)-debit)>R("4.34")
print("PASS leading slope alone, three collars, outer polynomial cutoff 2050")
print("No stationary coefficient or physical tail bound supplied.")
