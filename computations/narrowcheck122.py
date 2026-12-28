"""Compare the independently rerun narrow samples with the standard table."""
from pathlib import Path
from reconstruct121 import parse,B,ctx
if not __debug__:raise ValueError
ctx.dps=1260
for i in [0,53,107,214]:
    u=parse(Path(f'circle122/node-{i}.log').read_text(encoding='ascii'),i)
    v=parse(Path(f'narrow122/node-{i}.log').read_text(encoding='ascii'),i)
    assert u.contains(v) and max(v.real.rad(),v.imag.rad())<B('1.02e-1131')
    print('PASS narrower enclosure contained at',i,'with radius below 1.02e-1131')
