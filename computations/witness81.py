"""Frozen rational filter and its independently checkable finite witnesses.
Run without third-party libraries via python -I -S -B -c "import sys; sys.path.insert(0,'.'); import witness81; witness81.verify()"
"""
import json
from pathlib import Path
from fractions import Fraction as F
from window81 import synthesize,Proposal,check

HERE=Path(__file__).resolve().parent
def vector(xs):return [str(a) for a in xs]
def data(rule,result):
    return dict(xs=vector(rule.xs),recent=vector(rule.now),
                sections=[[str(q),vector(v)] for q,v in rule.sections],
                interval=vector((rule.radius.l,rule.radius.r)),
                proof=[[vector(v.z),vector(v.u),vector(v.q)] for v in result.witnesses()])

def freeze():
    p=dict(a=[0,'.01','.23','.45','.91'],D='.001',bank=[['.3','1e-6'],['.7',4]],
           B=12,J=16,precision=155)
    z=data(*synthesize(**p))
    (HERE/'witness81.json').write_text(json.dumps({'input':p,'filter':z},indent=2)+'\n',encoding='utf8',newline='\n')

def freeze_slow():
    p=dict(a=[0],D=0,bank=[['1/4',s] for s in ['1e-30','1e-20','1e-10','1e-4']],
           B=2,J=16,precision=430,depth=10,coupled='cycle')
    z=data(*synthesize(**p))
    (HERE/'slow81.json').write_text(json.dumps({'input':p,'filter':z},indent=2)+'\n',encoding='utf8',newline='\n')

def verify(slow=False):
    a=json.loads((HERE/('slow81.json' if slow else 'witness81.json')).read_text(encoding='utf8'))
    b=a['filter']
    states=[Proposal(*[tuple(map(F,v)) for v in s]) for s in b['proof']]
    rule,verdict=synthesize(**a['input'],witnesses=states)
    check(b==data(rule,verdict))
    l,r=rule.radius.l,rule.radius.r
    if slow:
        check(l>F('.03124999999') and r<F('.031250544') and r/l-1<F('.0000174'))
        print('PASS frozen four-rate recursive rule, exact moments and shifted gap < 0.00174%')
        return rule
    check(l>F('.00392251') and r<F('.00396293') and r/l-1<F('.0104'))
    print('PASS frozen mixed filter, exact coefficients, moments and shifted gap < 1.04%')
    return rule

if __name__=='__main__':
    verify()
    verify(True)
