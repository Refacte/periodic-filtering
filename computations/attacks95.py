'''Negative controls on the signed and two-sheet certificates.
Use alongside the pristine scripts. These mutations are tests only.'''
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from finite93 import need
def reject(name,src,a,b):
    need(src.count(a)==1,a)
    code=compile(src.replace(a,b),'mutated','exec')
    try:
        with redirect_stdout(StringIO()):exec(code,{'__file__':__file__})
    except ArithmeticError:
        print('PASS rejected',name)
        return
    raise AssertionError(name)
s=Path('Sheet95.py').read_text()
for name,a,b in [
    ('inverted characteristic sign','z=-1/(1+I','z=1/(1+I'),
    ('reversed delayed hat','+2*z**n*(v1-u1)','-2*z**n*(v1-u1)'),
    ('wrong pair Jacobian','e[5]=CD','e[5]=-CD'),
    ('wrong branch seed','m+w0,l+k*w0','m-w0,l-k*w0'),
    ('wrong discriminant bracket','lo=F(908351084186289487','lo=F(908351084186289507'),
    ('wrong initial site bracket','8932563218503203*100','8932563218503206*100')]:
    reject(name,s,a,b)
t=Path('signed95.py').read_text()
reject('inflated signed interpolation factor',t,'F(55,100)','F(59,100)')
reject('false sharper margin',t,'s<F(87,100)','s<F(85,100)')
