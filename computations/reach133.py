"""A deeper chart at the same site to cover the first complete doubling block."""
import wide118 as w,inspect
from flint import arb as B
from hashlib import sha256
from pathlib import Path as P
assert __debug__ and sha256(P("wide118.py").read_bytes()).hexdigest()=='89c162875c70a713d9c820be32cf7b71a20a20b73ef24d9a7a2e1df6961b22bc'
w.inputs()
a=w.seed()
u=inspect.getsource(w.chart)
assert u.count("mindet>R('.005')")==1
ns=dict(vars(w))
exec(u.replace("mindet>R('.005')","mindet>0"),ns)
D='.000885'
s='.01554'
L=6751
bound=ns['chart'](D,s,L,w.low(a,D))
print("chart",D,s,L,bound.str(10),flush=True)
assert bound<B('.085')
