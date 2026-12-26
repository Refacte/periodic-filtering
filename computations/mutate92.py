'''Hostile checks of the published price certificate. No files are modified.
Run python -B -S mutate92.py beside tie91.py and low88.py.
'''
from pathlib import Path
from io import StringIO
from contextlib import redirect_stdout

src=Path(__file__).with_name('tie91.py').read_text(encoding='utf8')
def run(code):
    out=StringIO()
    with redirect_stdout(out):
        exec(compile(code,'tie91.py','exec'),{'__name__':'__main__'})
    return out.getvalue()

if run(src).splitlines()!=Path(__file__).with_name('tie91.log').read_text().splitlines():
    raise ArithmeticError('base transcript differs')
for case,find,sub in [
    ('unsigned odd inverse','*iz**(3*K)','*(-iz)**(3*K)'),
    ('missing trajectory correction','C+2*beta*Q*(1-m)','C'),
    ('half-rate slope','dh/(2*den)','dh/den'),
    ('lost seed and drift product','n*d*seeds[j]+',''),
    ('transposed base displacement','dc(f,e,iz,1)','dc(f,e,1,iz)'),
    ('missing discount','Q/(t*m**2)','Q/(m**2)'),
    ('cut away tail at 12','range(100)','range(12)'),
    ('wrong reflected sign','f=r*z*e','f=-r*z*e'),
    ('second multiplier omitted','chi=pi2(1) if free else R(1)','chi=R(1)'),
    ('missing cubic tangent','+dc(x,y,p,q)','')]:
    if src.count(find)!=1:raise ValueError(case)
    try:run(src.replace(find,sub))
    except ArithmeticError:
        print('PASS rejected',case)
    else:raise ValueError('surviving change '+case)
