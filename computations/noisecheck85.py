'''Second check of the strict noise gaps with different enclosure routines.'''
from compressed85 import F,Box,Cell,check,box,mid,swift,total
from assembled84 import lower
from verify84 import decimal
from functools import lru_cache

def run(a,l,c,z,q,s,u,threshold):
    l=F(l);a=F(a);q=F(q);s=F(s);D=s*s
    bank=((c,a),(1-c,l))
    knots=[(0,F(1,2)),(0,-F(1,2)),(-D,F(1,2)-2*s)]+[(0,F(v)) for v in u]
    L=lower([0],D,bank,knots,240)
    @lru_cache(None)
    def E(t):return Box(1) if t==0 else swift(box(t),240)
    Q=[Box(F(x)*(1-c)*l) for x in z]
    n=len(Q);Q.append((1-c)*l*E(n*l)*q)
    check(Q[0].l==Q[0].r==0)
    U=F(0)
    for j in range(n):
        B=Cell([a,l],[c*a*E(a*j),(1-c)*l*E(l*j)],[Q[j],Box(0)],[Q[j+1],Box(0)],210,E)
        U+=B.area([Box(1),Box(1)],24).r
    for (w,t),value in zip(bank,[0,q]):
        A=w*t*E(n*t)
        B=Cell([t],[A],[value*A],[value*A*E(t)],210,E)
        U+=(B.area([Box(1)],24)/(1-E(t))).r
    check(L-U>threshold)
    print('a',a,'slow',l,'D',D,'upper',decimal(U,True,18),'lower',decimal(L,False,18),'gap',decimal(L-U,False,18))

if __name__=='__main__':
    run(10,'1e-6',F(1,2),[0,18,'-1/5','1/7','1/13'],'3/32','1/32',['-1/8','1/24',0,0],F(6,10**10))
    run(12,1,F(120000,120001),[0,'0.5336','-0.00392','0.00601','0.00126','0.000655','0.0002'],
        '0.088','1/64',['-0.22','0.04','-0.11','-0.035','-0.07','-0.06','-0.06'],F(4,10**11))
    print('PASS independent noise rechecks')
