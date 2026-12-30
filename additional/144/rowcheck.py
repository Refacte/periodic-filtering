"""Independent exact recheck of the compact Lean entry table and negative controls.
Run with assertions enabled in the review directory or point to the article directory.
"""
import sys
from pathlib import Path
from fractions import Fraction as Q
import re
if not __debug__: raise RuntimeError("Enable assertions")
art=(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/'../article')
raw=(art/'lean-risk/ArcRows.lean').read_text('utf8')
rows=[tuple(map(Q,r.split())) for r in re.findall('theorem row[0-9]+ : Good ([0-9. ]+) :=',raw)]
def recheck(rows):
    assert len(rows)==17
    last=Q(0)
    slack=[]
    for l,v,m,T,L,C,n in rows:
        assert last==l and v>l
        last=v
        assert 0<m<=T<=1 and 0<n<=1 and 0<L<Q('.55') and 0<C<1
        assert m*(1-l)<=Q('.23621')
        assert (1-T)**2<=Q('.40808')+l*l
        assert L >= 3*(T*(1-l)-Q('.23621'))/(Q('1.256')*Q('.23621')+(1+m-v)*T*(1-l))
        if C<Q('.312'):
            assert 1-2*L>0 and (1-4*L)/(1-2*L) >= (Q('.60') if C>=Q('.28') else Q('.82'))
        assert C>=Q('.27')
        assert T*T+v*(2-v)+C*C <= (1-n)**2
        # Test both endpoints of the affine lower bound instead of its slope.
        for ell in (0,L):
            margin=n*(1-C)*(3-5*ell)-v*(1-m)*(3-ell*(2+m-v))
            assert margin>0
            slack.append(margin)
    assert last==Q('.234')
    return min(slack)
m=recheck(rows)
print("PASS 17 closed intervals. Minimum affine margin",m)
assert m>Q('7.4e-7')
def reject(rows):
    try:recheck(rows)
    except AssertionError:return
    raise AssertionError("invalid certificate accepted")
for i in range(len(rows)):
    bad=rows.copy()
    bad[i]=(*rows[i][:6],Q(0))
    reject(bad)
    bad[i]=(rows[i][0]+Q('1e-12'),*rows[i][1:])
    reject(bad)
print('PASS rejected 17 erased lower bounds and 17 gaps of size 10^-12')
# Incorrect ways to handle the growth step do not give these margins.
assert Q('.470')*Q('1.5')/Q('1.26')+Q('1.154')/Q('1.26')+Q('.385')>Q('1.50')
assert Q('.27')+Q('.82')*Q('.525')/Q('1.365')>Q('.551')
assert Q('1.27')-Q('.141')*Q('1.50')-Q('.271')/Q('.30')<Q('1.26')*Q('.551')
print('PASS failures of independent maximization, unsigned addition, and premature adverse step')
