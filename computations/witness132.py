"""Independent Decimal and dyadic reconstruction for a kernel integer check."""
from pathlib import Path as P
from decimal import Decimal,localcontext
from fractions import Fraction as Q
import json,sys
from evidence129 import positions
from evidence132 import verify
from more128 import indices
assert __debug__
def num(line):
    with localcontext() as ctx:
        ctx.prec=240
        x,y=map(Decimal,line.split(' upper bound [')[1].rstrip(']').split(' +/- '))
        z=(x+y).scaleb(1410)
        assert z==int(z)>0
        return int(z)
def xy(line,i):
    j,a,b,c,d=map(int,line.split()[2:])
    assert i==j and min(b,d)>=-5000
    return (a<<(5000+b),c<<(5000+d))
def source():
    root=P('circle132')
    d=verify(root,mutate=False)
    paths={r['i']:root/r['file'] for r in map(json.loads,(root/'runs.jsonl').read_text().splitlines()) if r['ok']}
    lines=[]
    for i in range(215):
        a=paths[i].read_text().splitlines()
        j,k=xy("position prior "+" ".join(positions[i]),i)
        u,v=xy(a[1],i)
        T,R,F=map(num,a[2:5])
        assert d[i][:3]==tuple(Q(t,10**1410) for t in (R,T,F))
        assert d[i][3]==Q((u-j)**2+(v-k)**2,2**10000)
        assert d[i][4]==(Q(u,2**5000),Q(v,2**5000))
        lines.append(f'({i}, {R}, {T}, {F}, {abs(u-j)}, {abs(v-k)})')
    return """import Init
namespace Filter132.Arithmetic
set_option maxRecDepth 16000
set_option maxHeartbeats 0
abbrev Row := Nat × Nat × Nat × Nat × Nat × Nat

-- R,T,F in units of 10^(-1410), shifts in units of 2^(-5000).
def rows : List Row := [
"""+',\n'.join(lines)+"""]

def prior : List Nat := """+str(indices)+"""
def check : List Row → Nat → Nat → Nat → Bool
  | [], i, c, total =>
    i == 215 && c == 188 && decide (total < 429 * 35 * 10^54)
  | (j,r,t,f,x,y) :: l, i, c, total =>
    let w := if i == 0 then 1 else 2
    let fee := 23900000000*r+11500000*t+4*f
    j == i && decide (r < 10^112) && decide (t < 10^112) && decide (f < 10^112) &&
    decide ((x*x+y*y) * 10^2336 < 68^2 * 2^10000) &&
    check l (i+1) (if prior.contains i then c else c+1) (total+w*fee)

theorem measured : check rows 0 0 0 = true := by decide +kernel

-- Upper amplification with 2π² < 19.7393 and b > 4503063779.
def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

theorem slot_cost :
    35*(197393 * 10^8)^307 * 100 <
      22 * 10^1356 * 6381510^307 * fact 304 * 226 * 227 * 4503063779 := by
  decide +kernel

#print axioms measured
#print axioms slot_cost
end Filter132.Arithmetic
"""
if __name__=='__main__':
    p=P('../lean/arithmetic132/Measured132.lean')
    assert sys.argv[1:] in ([],['--write'])
    b=source().encode()
    if sys.argv[1:]:
        p.parent.mkdir(exist_ok=True)
        p.write_bytes(b)
    assert p.read_bytes()==b
    print('PASS 215 indexed rows, Decimal vs rational upper bounds, dyadics and Lean source')
