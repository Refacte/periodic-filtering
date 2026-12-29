"""Regenerate the rounded Fourier input and raw-price kernel checks."""
from integer134 import inputs,transform,table,B,P,N,F,Q,sys,re,json,hashlib
from docket134 import read
assert __debug__
def generate(ys,raw,n=245):
    powers,y=transform(ys)
    head="""import Dots134
open Filter134.Dots
namespace Filter134.Input
set_option maxRecDepth 60000
set_option maxHeartbeats 0

abbrev Z := Int × Int
def q : Int := 2^5600
def conj (p : Z) : Z := (p.1, -p.2)
def norm (p : Z) : Int := p.1^2+p.2^2
def times (p t : Z) : Z := ((p.1*t.1-p.2*t.2)/q, (p.1*t.2+p.2*t.1)/q)
def power (i : Nat) := conj (phase i)
def w := power 1
def endError : Z :=
  let p := times (power 488) w
  (p.1-q, p.2)
def verifyPhase : Nat → Bool
| 0 => power 0 == (q,0)
| i+1 => times (power i) w == power (i+1) && verifyPhase i

theorem proposal :
    9997*q < w.1*10000 ∧ w.1*10000 < 10001*q ∧
    126*q < w.2*10000 ∧ w.2*10000 < 130*q ∧
    norm w < (q+3)^2 ∧ verifyPhase 488 = true ∧ norm endError < 10^8 := by
  decide +kernel

theorem fine :
    2^60 * 10^1660 < q ∧ 2*59^340*q < (10^7)^340 := by
  decide +kernel

def mesh (z : Z) : Z := (59*z.1/10000000,59*z.2/10000000)
def horner (t : Z) : Nat → Z → Z
| 0, a => a
| k+1, a =>
  let u := times t a
  horner t k (u.1 + q/(2*((k:Int)+1)), u.2)
def strip (z : Z) := horner (mesh z) 340 (0,0)

"""
    head+=table('raw',ys[:n])
    head+="""
def formed (i : Nat) : Bool :=
  decide (norm (raw i) < 4*q^2) && times (strip (power i)) (raw i) == sample i
def group (i : Nat) : Nat → Bool
| 0 => true
| k+1 => formed (i+k) && group i k
"""
    for i in range(0,n,35):
        head+=f'theorem rows{i} : group {i} {min(35,n-i)} = true := by decide +kernel\n'
    head+="""
-- Regular, terminal, fold. Units 10^(-1730), rounded UP.
abbrev Row := Nat × Nat × Nat × Nat
def prices : List Row := [
"""+',\n'.join(str(c) for c in raw)+"""]
def check : List Row → Nat → Nat → Bool
| [], j, s => j == 245 && decide (s < 489*10^116)
| (i,r,t,f)::l, j, s =>
  let e := 23900000000*r+11500000*t+4*f
  i == j && decide (r < 10^130) && decide (t < 10^130) && decide (f < 10^130) &&
  check l (j+1) (s + (if j == 0 then 1 else 2)*e)

theorem fees : check prices 0 0 = true := by decide +kernel
"""
    for nm in re.findall(r'^theorem (\S+)',head,re.M):head+='#print axioms '+nm+'\n'
    return head+'end Filter134.Input\n'
def rows(path):
    checked=read(path,489,2351)
    def charge(s):
        a,b=map(F,s.split('[')[1][:-1].split(' +/- '))
        return -((-(a+b)*10**1730)//1)
    raw={}
    for r in map(json.loads,(path/'runs.jsonl').read_text().splitlines()):
        i=r['i']
        t,o,f=map(charge,(path/r['file']).read_text().splitlines()[5:8])
        assert checked[i][2]<=F(23900000000*o+11500000*t+4*f,10**1730)
        raw[i]=(i,o,t,f)
    return [raw[i] for i in range(245)]
if __name__=='__main__':
    path=P('circle134')
    s=generate(inputs(path),rows(path)).encode('utf8')
    f=P('../lean/dots134/Input134.lean')
    if '--write' in sys.argv:f.write_bytes(s)
    assert f.read_bytes()==s
    print('PASS 245 raw dyadics, 245 envelopes and kernel test source',hashlib.sha256(s).hexdigest())

