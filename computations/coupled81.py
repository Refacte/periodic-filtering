"""Reproduce the alternative boundary designs and check exact affine moments."""
from replay81 import cases
from window81 import synthesize,check,F
def run():
    for i,B,mode,d,limit in [(2,12,True,8,'.0097'),(3,12,True,8,'.0132'),
                             (3,12,'cycle',10,'.0000174'),(3,2,'cycle',10,'.0000174'),
                             (5,12,True,8,'.0507')]:
        a,D,bank,_,J,_=cases[i]
        prec=430 if i==3 else 155
        rule,res=synthesize(a,D,bank,B,J,prec,d,coupled=mode)
        ratio=rule.radius.r/rule.radius.l-1
        check(0<ratio<F(limit))
        if i==3 and mode=='cycle':
            check(rule.radius.l>F('.03124999999') and rule.radius.r<F('.031250544'))
            check(rule.rounding<F('3e-40'))
        if i==2 or (i==3 and B==2):
            again,_=synthesize(a,D,bank,B,J,prec,d,coupled=mode,witnesses=res.witnesses())
            check(again.now==rule.now and again.sections==rule.sections)
            check(again.radius.l==rule.radius.l and again.radius.r==rule.radius.r)
        print(i,B,mode,'%.10g %.10g %.9g'%(float(rule.radius.l),float(rule.radius.r),float(ratio)),flush=True)
    print('PASS linked ends, cyclic scaling, exact rational moments and repeated checks')
if __name__=='__main__':run()
