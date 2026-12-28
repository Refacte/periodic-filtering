"""A second blocking and precision schedule. Check printed decimal containment as rationals."""
from fractions import Fraction as Q
from pathlib import Path
import contextlib,io
from flint import ctx
import shoot120 as sh
if not __debug__:raise ValueError
src=Path("shoot120.py").read_text()
src=src[src.index('def shot('):src.index("if __name__")]
assert src.count('j%64')==1 and src.count('1e-876')==2
src=src.replace('j%64','j%128').replace('906','948').replace('1e-876','1e-906').replace('1e-880','1e-910')
env=dict(vars(sh))
exec(src,env)
with contextlib.redirect_stdout(io.StringIO()):
    A,T,a=sh.seed()
    d,e,r=env['shot'](A,T,a)
assert r<sh.B('1e-870')
rows=[line[10:-1].split(' +/- ') for line in Path('shoot120.log').read_text().splitlines() if line.startswith('endpoint [')]
assert len(rows)==2
for x,(val,rad) in zip((d,e),rows):
    assert x.is_exact()
    gap=abs(Q(str(x.fmpq()))-Q(val))+Q(str(r.upper().fmpq()))
    assert gap<Q(rad)<Q('1e-850')
print('PASS 128-step blocks with 948 decimal digits, certified endpoint radius below 1e-870')
print('PASS both exact decimal intervals contain the tighter terminal values')
