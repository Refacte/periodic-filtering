"""Price the actual observation disk. Keep the Section 641 operator defect.
Use the stored centers only under the arithmetic hypotheses of Sections 687-688.
"""
from transwide118 import *
from fractions import Fraction as Fr
def checkq():
    data,_=unpack(inp('chain117.json','6fc158fc6f16e10ebe87f60e5ecdf62518b004e9b4812836b305dbb78989b1e8'))
    buf=json.loads(inp('jets118.gz','c4a5196e906b9ebd5fd57b3ad38a4d45288c73ad38516c6f20e2d533d7564dbb',True))
    assert [v[0] for v in buf]==list(range(J,-1,-1))
    ctx.prec=340
    ctx.cap=1
    a=S([data[0][0]])
    c=1-2/(1+(2*a).exp())
    Pinv=inv((S([1]),S([1]),S([c[0].mid()]),S([(c[0]-2*a[0]).mid()])))
    Q=B(0)
    for i in range(1,J):
        x=tuple(S([B(t[0]).mid()]) for t in buf[J-i][1:3])
        _,C=curr(x,a,c)
        Q=max(Q,mnorm(mm(Pinv,inv(C))).upper())
    print('maximum constant regular preconditioner',Q.str(10))
    assert Q<50
    u=Fr(6381510,10**12)*2048
    assert Q<50 and 50+u*3000<90 and 58733+u*88000<60000
    assert Fr(78000000,10**9-1)+Fr(14000000000,2**229)<Fr('.08')
    other=90*Fr('1e-1130')
    dJ=Fr('1.4')*(560*4*Fr('1e-1150')+Fr('1.11')*2800000*Fr('1.11e-1130'))
    fold=Fr('1e-1120')
    paid=77000000*other+60000*dJ+Fr('4.008')*fold+Fr('.08')*max(other,dJ,fold)
    assert paid+Fr('2e-1121')<Fr('3.40e-1119')
    print('PASS regular, terminal, inverse and center debits')
def checkread():
    import center123,inspect
    code=inspect.getsource(center123.read)
    assert code.count('8.01e-1119')==1
    code=code.replace('8.01e-1119','3.40e-1119')
    assert code.count('Q(cost,N*D)')==1
    code=code.replace('Q(cost,N*D)','Q(1)')
    D=dict(vars(center123))
    exec(code,D)
    d=D['read']()
    from green123 import phi,q
    v=phi(248)*d[248]-phi(246)*d[246]
    print('difference 248',v.lower().str(10),v.upper().str(10))
    assert -244<v<242
    assert B('-.32')<d[245]
    x=(d[248]+q(248)/phi(248))*248*247/(227*226)
    assert B('26.58')<x<B('31.07')
    for j in (243,244):
        print('anchor',j,(phi(j)*d[j]).lower().str(12),(phi(j)*d[j]).upper().str(12))
    floors=[50283149468902,36388323501759]
    coeff=[(B(i)+B('.5','.5'))/10**16 for i in floors]
    root=((B('24.2469')**2-sum(k*(phi(243+i)*d[243+i])**2 for i,k in enumerate(coeff)))/B('.006109')).sqrt()
    assert B('289.88679')<root-B('4e-11') and root+B('3e-6')<B('289.88714')
    print('radius with anchors',(root-B('4e-11')).lower().str(12),(root+B('3e-6')).upper().str(12))
if __name__=='__main__':
    checkq()
    checkread()
