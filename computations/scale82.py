'''Scaling check with panel count proportional to taper length.'''
from overlap82 import design,check,F
for k in (3,6,12,24):
    rule,_=design([0],0,[(1,'1e-6')],k=k,J=8*k,depth=8,precision=165)
    gap=rule.radius.r/rule.radius.l-1
    check(0<k*k*gap<5 and rule.moments()==(1,10**6))
    print(k,8*k,'%.10g %.10g %.10g'%(rule.radius.r,gap,k*k*gap),flush=True)
print('PASS proportional panels and exact mass and first moment')
