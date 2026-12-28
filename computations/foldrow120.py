"""Repeat larger119 with two extra checks and a reweighted terminal row."""
from pathlib import Path
import hashlib
if not __debug__:raise RuntimeError
src=Path("larger119.py").read_bytes()
assert hashlib.sha256(src).hexdigest()=="8fa7e0e18e234d3777991d1733bf7a950ddf260d7791f3cd649f9aef09b3fef2"
src=src.decode('utf8')
def add(where,content):
    global src
    assert src.count(where)==1
    src=src.replace(where,where+'\n'+content)
add('    rhs=zJ',"""    assert norm(subst(y,2))<2
    mxrhs=vn(rhs)""")
add('        mxs=max(mxs,vn(dy))','        mxrhs=max(mxrhs,vn(rhs))')
add('    adj=bias+dot(row,zJ)',"""    outer=rownorm([subst(v,2) for v in row])
    print('signed intercept and doubled radius row',brief(mxrhs),brief(outer),flush=True)
    assert outer<153000 and mxrhs<B('2.1e-41')""")
ns={'__name__':'fold_row_replay'}
exec(compile(src,'augmented_larger119.py','exec'),ns)
ns['main']('jets118.gz',11)
