"""Outward arithmetic checks for Effective101 and the moving fold.
The analytic implications and local regularity are proved in the supplements.
"""
from flint import arb as A, ctx
ctx.prec=220
def need(x):
    if not x:raise ArithmeticError
def e(m):return A(10)**m
δ,B,V,R,ε=map(e,[-100,260,10000,-300,-100000])
b=B/2
need(100/b.sqrt()<e(-124) and e(108+9-123)<e(-5))
need(2*4*A.pi()*e(6)<e(12))
need(((B-b)*δ)>1000000 and A(-1000000).exp()<e(-110000))
need(e(400)*(2*ε).sqrt()+e(280)*((2*ε).sqrt()+4*V*ε)+2*e(-100000)<e(-48000))
need(e(6)/(V/2).sqrt()+e(400)*(2*ε).sqrt()+e(-100000)<e(-4900))
need(ε**A('.333333333333')*(1-ε.log())<1)
print('PASS weighted sum, Parseval and far-right comparisons')
need(e(11)*(36*e(-17)+e(10001)*(e(-38000)+3*ε))<A('.01'))
cost=(1+(B+1)/36)**12
need(cost<e(3140) and (e(-47990)+(B+1)*e(14)*ε)*cost<e(-44000))
need(B*e(20)*21*R*20*R<R)
need(10*R**(-5)*e(-4900+12)<e(-3380))
need(14*(4*e(-48000)*R**(-4)+6*ε*R**(-5))<e(-46000))
need(4*V*(e(-43000)+e(-46000))+4*e(-3380)+2*e(-10000)<e(-3000))
need(104*e(-90)+e(-3000)<e(-80))
print('PASS frame, high-band radius and four-degree projected inversion')
need(A(4200).exp()*e(-3000)/(4*A.pi())<e(-1100))
need(A('.014')*(-2/A(1).exp()).exp()/(2*5040)>e(-7))
need((A('62.5')).exp()*A('.004')/128>e(20))
print('PASS signs through scaled argument 200 and positive cut thereafter')
need(A('.00281')/A('.006')<A('.69')**2)
need(2*A('.006')-A('.00261')/A('.3')>A('.003'))
need(2*A('.0062')+A('.00261')/A('.3')<A('.022'))
need(e(-84)/A('.098')<e(-82))
need(A('.5')*A('.0015').sqrt()>A('.02')*A('.6').sqrt())
need(A('.05')*(2*A('.098')/A('.022')).sqrt()>A('.149'))
need(A('.098')**2*A('.022')/2<A('.000107'))
need(A('.098')*A('.158')>A('.0154'))
print('PASS root counts, curvature allowances, Taylor disk and jump margins')
# A unit impulse at m invalidates the shortened estimate for unrestricted forcing.
for m in (4,32,128,1024):
    need(1/(A(m)+1)>A(m//2)/m**2)
print('PASS direct forcing negative control at four sizes')

# Absorption, amplification and quantitative asymptotic.
need(2*(e(109)+δ**2*(e(226)+2*e(109)/δ))<e(110))
need(e(110)*e(10)*e(-123)<A('.002'))
L=1-ε.log()
need(e(3700)*ε*L<e(-250))
need(3*e(3140)*(e(461)*L+e(14)*(B+1))<e(3700)*L)
need(2*e(151+3700)+4<e(4000))
print('PASS test norm absorption and displacement constants')
need(A('.5')*A('.0015').sqrt()>A('.02')*A('.6').sqrt())
C=2*e(3)*A('.02')**(-3)
c1=C*A('1.5')/A('.149')
c2=e(4)*A(15000)**A('1.5')*A('-1.5').exp()
c3=A(2)**A('1.5')*20000/A(1).exp()
c4=e(11)*A(200)**A('2.5')*A(-64).exp()
need(c1<e(9)*3 and c2<5*e(9) and c3<60000 and c4<1)
need(c1+c2+c3+c4<e(10))
print('PASS relative error constant 10^10 including all four contributions')
