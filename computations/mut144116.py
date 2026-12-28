"""Check endpoint components and deliberately damage the amplitude extraction.
Run from the edition root with the verified proj115.json. Does not change files.
"""
import json,hashlib,re
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from flint import arb as B
from prefix114 import initial
if not __debug__:raise SystemExit("enable assertions")
def verified(file,sha):
    raw=Path(file).read_bytes()
    assert hashlib.sha256(raw).hexdigest()==sha
    return raw.decode()
source=verified("multi115.py","e047b28410d79a291ebd4a1c872f4fb55422680233d5b4f8d5e8b0b1702f6e14")
res=json.loads(verified("proj115.json","f859ac9ccd6cdbd29367efb7d3e0252ec4cde2146cec5eebc719447be2676a2b"))
# Degree 11 suffices for the gauge. The observed returns are shared inputs.
data,out=initial(11,11,B(2)**-24)
def serial(s):
    assert s.prec>=12
    return [s[i].str(310) for i in range(12)]
raw=json.dumps([[serial(x) for x in data],[[serial(x) for x in row] for row in out]])
expected=[s.split() for s in Path('diag114-34.txt').read_text().splitlines() if s.startswith('amplitudes ')]
def components(text):
    lines=[s for s in text.splitlines() if s.startswith('J ')]
    if len(lines)!=11:return False
    for j,line in enumerate(lines):
        l,r=map(B,re.findall(r'\[[^]]*\]|\S+',line.split(' ',2)[2]))
        _,idx,x,y=expected[j]
        assert int(idx)==int(line.split()[1])==j
        if not (abs(l/B(x)-1)<B('1e-8') and abs(r/B(y)-1)<B('5e-7')):return False
    return True
def test(s):
    ns={'__name__':'guard_check'}
    exec(compile(s,'guard_check','exec'),ns)
    log=StringIO()
    with redirect_stdout(log):
        try:ns['combine'](raw,res)
        except ArithmeticError:return False,False
    return True,components(log.getvalue())
assert test(source)==(True,True)
assert components(Path('multi115.log').read_text())
print('PASS both endpoint components at orders zero through ten')
for label,x,y,target in [
 ('zero positive side','right=-he','right=0*he',True),
 ('reverse positive phase','(-pi*i*y).exp()','(pi*i*y).exp()',True),
 ('conjugate positive harmonic','right=-he*(A*adj).exp()*cm','right=-he*(A*adj).exp()*cp',True),
 ('reverse positive sign','right=-he','right=he',False),
 ('reverse projection','v*(2*pi*i*j/P).exp()','v*(-2*pi*i*j/P).exp()',False),
 ('reverse negative gauge','si-adj','si+adj',False),
 ('reverse mean','+pi*i*cm','-pi*i*cm',False),
 ('omit conjugation','cm[j].conjugate()','cm[j]',False)]:
    assert source.count(x)==1
    assert test(source.replace(x,y))==(target,False),label
    print('PASS rejection by',('added component guard' if target else 'original guard'),label)
