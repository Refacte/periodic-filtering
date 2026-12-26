'''Validated bridge to s = 3 for both profiles and both observables.
Run beside profiles99.py and drift99.py using python-flint 0.9.0.
See Bridge100.md for the analytic bounds and exact cancellations.'''
from pathlib import Path
src=Path('profiles99.py').read_text().split('f,g=solve(210)')[0]
exec(src)
f,g=solve(210)
build(210,600)
need(B('1.88')<rho<2 and B('.95')<a<1 and r<B('.03') and bd>2)
need(all(z.prec>=601 for z in (R0,R1,J,L,L2,N1,N2)))
for z in (f,g):
    need(sum(abs(y)*B('.27')**i for i,y in enumerate(z))<B('.60'))
print('PASS analytic input radii and arithmetic precision')

scale=[B(0)]+[3**(B(j)/2)/(B(j)/2).gamma() for j in range(1,603)]
need(sum(scale[j]*4**j for j in (601,602))*2*10**5<B('1e-100'))
need(all(R0[j].contains(0) and R1[j].contains(0) for j in range(1,211)))
need(sum((abs(R0[j])+abs(R1[j]))*scale[j] for j in range(211,601))<B('.40'))
mx=(20/(3*B(1).exp()*B('1.88')*B(105).log()))**20
need(B('.41')*mx*5/(3*B('.12'))<B('5.2e-11'))
print('PASS defect through 600, Cauchy tail and gamma gain below 5.2e-11 after inversion')

ctx.prec=190
weights=[B('.12'),B('.58'),B('.24'),B(1)]
ratios=[[B(0)]+[(B(85)-B(o)/2).gamma()/(B(85)-B(o)/2+B(j)/2).gamma()
                  for j in range(1,169)] for o in (0,1)]
for cell in range(120):
    x=B(cell+1)/40
    I=(B(cell)/40).union(x)
    for i in (0,1):
        y=(-1 if i else 1)*(-I).exp()
        v,u,w,m=[(a0+b0-y*(b0-a0))/2 for a0,b0 in zip(M[0],M[1])]
        rat=(x/(1-(-x).exp()) if i else 1/(1+y))/(bd*(1+r*y))
        need((abs(m)+abs(u))*rat<5 and (abs(w)+abs(v))*rat<5)
        rs=[B(0),B(0)]
        for j in range(1,169):
            ind=i^(j%2)
            expo=(j+1)//2-1 if i else j//2
            weight=x**expo*ratios[ind][j]
            for l,(q,Y,Z) in enumerate([(t,L,L2),(h,N1,N2)]):
                hh=(y-1)*q[j]
                cc=((1-r*y)*Y[j]-Z[j])/a**2
                for num,val in enumerate([m*hh-u*cc,-w*hh+v*cc]):
                    rs[num]+=abs(val*rat)*weight*weights[2*ind+l]/weights[2*i+num]
        need(max(v.upper() for v in rs)<B('.87'))
print('PASS 120 cells, inverse below 5 and weighted derivative through 168 below .87')

ratio=4*(B(3)/84).sqrt()
need(10**9*ratio**169/(1-ratio)<B('.01'))
# Higher perturbations at radius rad. Includes a factor d for differentiation.
rad=B('1e-9')
t0=48*rad*B(4)**(-B('83.5'))
need(t0<B('.01'))
higher=50*10**5*48*3*t0/(1-ratio)
need(higher<B('.01'))
need(B('5.2e-11')+B('.89')*rad<rad)
print('PASS analytic derivative tail and nonlinear contribution below .01 each, invariant ball')
need(B('1.60').exp()<5)
need(2*B('1.6')*5+(2*B('1.6')**2+4+B('3.2'))*5+B('3.2')*5<100)
need(B('3.2')*5+20/B('.95')<100)
need((400/(1-ratio)+higher)*rad<B('2e-6'))
need((B('2e-6')+B('1e-100'))*5040<B('.011'))
for j in range(192):
    s=(B(j)/64).union(B(j+1)/64)
    for q0 in (1,2):
        for z in (t,J):
            v=B(0)
            for n in range(q0+2*((600-q0)//2),q0-1,-2):
                p=B(n)/2
                v=p*z[n]+s*v/(p+1+rho*s)
            need(v>B('.025'))
print('PASS 192 cells, normalized polynomials above .025, total loss below .011 on (0,3]')

