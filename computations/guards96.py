'''Additional guard tests for the parameter proof and historical rounding check.'''
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
from random import Random
from finite93 import need
p=Path('round95.py')
s=p.read_text()
need(s.count('F(worst,scale)+tail<=2')==1)
with redirect_stdout(StringIO()) as out:
    exec(compile(s.replace('F(worst,scale)+tail<=2','F(worst,scale)+tail<2'),'stricter','exec'),
         {'__name__':'__main__','__file__':str(p)})
need(out.getvalue().splitlines()==p.with_suffix('.log').read_text().splitlines())
print('PASS original 80 strict inequalities with explicit strict comparator')
s=Path('recheck96.py').read_text()
k=s.index('S=10**32')
g={}
exec('from decimal import localcontext, Inexact, Decimal as DD\nfrom finite93 import need\n'+s[k:s.index('def cir(')],g)
rng=Random(56)
for n,m in [(1,2),(21,21),(21,22),(22,22),(301,809),(1649,1649)]:
    x=[rng.randrange(-10**32,10**32) for _ in range(n)]
    y=[rng.randrange(-10**32,10**32) for _ in range(m)]
    xs=[sum(x[i]*y[j-i] for i in range(max(0,j-m+1),min(n,j+1))) for j in range(n+m-1)]
    need(xs==g['conv'](x,y))
print('PASS six exact convolution comparisons through full packed lengths')
try:g['conv']([10**40]*42,[10**40]*42)
except ArithmeticError:pass
else:raise RuntimeError('overflow guard failed')
print('PASS excessive lane range rejected')
