"""Outward enclosures for the logarithmic coefficient in Shift102.md.
Run with Python 3.12 and python-flint 0.9.0 from the package root.
"""
from pathlib import Path

jet = {}
exec(Path('jet102.py').read_text().split("print('PASS inverse, data")[0], jet)
drift = {}
exec(Path('drift99.py').read_text().split("print('PASS critical")[0], drift)
B = jet['B']
need = jet['need']
response = -(jet['mi'] * jet['rates'])
slope = drift['a0']
rho = jet['rho']
b = drift['gamma0'] - drift['gamma']/2
need(jet['cols'][1] == (1, 1) and len(jet['cols']) == 118)
def physical(i):
    return response[i, 0]*slope + response[i, 1]
first = 4*physical(1)/jet['t'][1]
rhop = physical(118)
c = rhop + rho/2
omega = (B(233)/128).union(B(233)/128 + B('.002'))
single = rho*(b+omega)/4 - c/2
# The exact identity checked for consistency here follows from the cubic jet.
need((2*first+b+B('.5')).contains(0))
need(B('-1.429208') < rhop < B('-1.429207'))
need(B('-.488738') < c < B('-.488736'))
need(B('.960') < single < B('.963'))
print('PASS l derivative ratio, rho derivative, exponent coefficient',
      first.str(13), rhop.str(13), c.str(13))
print('PASS normalized radius single-log coefficient', single.str(7))

# Independent quintic ratio using the center recurrence of Sec. 322.
from math import factorial
from flint import arb_series as P, ctx
ctx.cap = 4
H = P([0,1])
z = -(-H/2).exp()
alpha = P([drift['a']])
def data(x):
    r = (-4*alpha).exp()
    ch = (alpha.exp()+(-alpha).exp())/2
    sh = (alpha.exp()-(-alpha).exp())/2
    chi = sh/ch
    C = [alpha**j*(sh if j%2 else ch)/factorial(j) for j in range(6)]
    S = [sh/alpha]
    for j in range(1,6):
        S.append(C[j-1]/j - S[-1])
    k = 4/(1-r*x)-2-chi
    c0 = (1-x)/(2*(1+x)+chi*(1-x))
    sp = S[1]/alpha
    base = S[0]-k*sp
    G = (k*S[0]-sp)/base-c0
    def term(j,m):
        F = alpha**(m-2)*(C[j]-(m+alpha*k)*S[j])/(base*factorial(m))
        return F+c0 if (j,m)==(1,1) else F
    return c0, G, term
for i in range(1,4):
    alpha -= H**i*(data(z)[1][i]/drift['ad'])
need(all(data(z)[1][i].contains(0) for i in range(4)))
# Inputs are scaled by h^floor((n-1)/2), using h instead of epsilon.
A = [P([]),data(z)[0]]
T = [P([]),P([1])]
def product(n,j,m,strip=False):
    if j+m==1:
        return A[n] if j else T[n]
    if j+m>n:
        return P([])
    a = int(j>0)
    return sum((A if a else T)[i]*product(n-i,j-a,m-1+a)*
               (H if not strip and (n%2 or i%2==0) else 1) for i in range(1,n-j-m+2))
def divide_h(p):
    need(p.prec>=4 and p[0].contains(0))
    return P([p[1],p[2],p[3]], prec=3)
for n in range(2,6):
    width,divisor,F = data(z**n)
    rhs = sum(F(j,k-j)*product(n,j,k-j,strip=bool(n%2))
              for k in range(2,n+1) for j in range(k+1))
    if n%2:
        # The exact odd factor of h was removed at the top product.
        divisor = divide_h(divisor)
    T.append(rhs/divisor)
    A.append(width*(T[-1]+product(n,1,1)))
ratio = T[5]/T[3]**2
need(ratio.prec>=3 and (ratio[0]-B('1.5')).contains(0)
     and (ratio[1]-rho).contains(0))
second = ratio[2]+rho**2-4*jet['t'][5]/jet['t'][1]
need((second-rhop).contains(0) and B('-1.429208')<second<B('-1.429207'))
print('PASS independent quintic ratio and rho derivative',ratio[2].str(13),second.str(13))
