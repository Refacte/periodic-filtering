"""Independent exact dot products and Lean input generation. Run from the computations directory.
No call to FLINT. The trigonometric input is a proposal, verified by integer tests.
The outward residual observations and analytic estimates remain external hypotheses.
"""
from fractions import Fraction as F
from pathlib import Path as P
from math import factorial
import mpmath as mp,sys,re,json,hashlib
assert __debug__
N=489
B=5600
Q=1<<B
def mul(z,w):
    a,b=z
    x,y=w
    return (a*x-b*y)>>B,(a*y+b*x)>>B
def norm(z):return z[0]**2+z[1]**2
def inputs(root):
    d={}
    def num(s,k):
        m=re.fullmatch(k+r' \[([\d.e+-]+) \+/- ([\d.e+-]+)\]',s)
        a,b=map(F,m.groups())
        assert 0<b<a and a+b<F('1e-1600')
        return a+b
    for r in map(json.loads,(root/'runs.jsonl').read_text().splitlines()):
        i=r['i']
        assert r['ok'] is True and r['exit']==0 and i not in d and 0<=i<=244
        assert re.fullmatch(fr'node-{i}-[0-9]+[.]txt',r['file'])
        raw=(root/r['file']).read_bytes()
        assert hashlib.sha256(raw).hexdigest()==r['sha']
        t=raw.decode('ascii').splitlines()
        assert len(t)==9 and t[0]==f'inputs {i} 489 2351 21000 4795' and t[-1]==f'PASS complete stationary path {i} 489 2351 21000'
        label,j,x,a,y,b=t[4].split()
        assert label=='position' and int(j)==i
        A,C=int(a)+B,int(b)+B
        assert 0<=A<=B and 0<=C<=B
        p=(int(x)<<A,int(y)<<C)
        assert norm(p)<4*Q*Q and (p[1]==0)==(i==0)
        d[i]=p
        assert all(num(t[j],n)>0 for j,n in enumerate(('terminal','ordinary','fold'),5))
    assert sorted(d)==list(range(245)) and len(set(d.values()))==245
    return [d[i] for i in range(245)]
def transform(Y):
    with mp.workprec(B+100):
        w=(int(Q*mp.cos(2*mp.pi/N)),int(Q*mp.sin(2*mp.pi/N)))
    assert abs(w[0]*10000-9999*Q)<2*Q and abs(w[1]*10000-128*Q)<2*Q
    assert norm(w)<(Q+3)**2
    powers=[(Q,0)]
    for i in range(N):
        z=mul(powers[-1],w)
        assert norm(z)<(Q+10**5)**2
        powers.append(z)
    assert norm((powers[-1][0]-Q,powers[-1][1]))<10**8
    assert 2**60*10**1660<Q
    tau=F('59e-7')
    assert 2*tau**340<F(1,Q)
    y=[]
    for p,r in zip(Y,powers):
        t=tuple(59*c//10**7 for c in r)
        h=0,0
        for l in range(340,0,-1):
            u,v=mul(t,h)
            h=u+Q//(2*l),v
        y.append(mul(h,p))
    roots=[(u,-v) for u,v in powers[:-1]]
    return roots,y
def dot(roots,y,k):
    return (-1)**k*sum((1 if i==0 else 2)*(u*roots[i*k%N][0]-v*roots[i*k%N][1]) for i,(u,v) in enumerate(y))
def floorK(k,z):
    return 100*z*197392088**k//(N*Q**2*59**k*4503063781*factorial(k-1))
def table(name,arr):
    def tree(n,k):
        if k-n==1:return name+str(n)
        j=(k+n)//2
        return '(if i < %d then %s else %s)'%(j,tree(n,j),tree(j,k))
    return ''.join(f'def {name}{j} : Int × Int := ({x}, {y})\n' for j,(x,y) in enumerate(arr))+'def '+name+' (i : Nat) : Int × Int := '+tree(0,len(arr))+'\n'
def lean(roots,y,m):
    a="""import Init

namespace Filter134.Dots
set_option maxHeartbeats 0
set_option maxRecDepth 60000
-- Integer inputs, on the common denominator 2^5600.
"""
    a+=table('phase',roots)+table('sample',y)
    a+="""
def term (k i : Nat) : Int :=
  let w := phase ((k*i)%489)
  let p := sample i
  p.1*w.1 - p.2*w.2
def acc (k : Nat) : Nat → Int
| 0 => term k 0
| i+1 => acc k i + 2 * term k (i+1)
def signedSum (k : Nat) : Int := if k%2 = 0 then acc k 244 else -(acc k 244)
def fac : Nat → Nat
| 0 => 1
| i+1 => fac i * (i+1)
def passes (k : Nat) : Prop :=
  (MINIMUM : Int) * 489 * (2^11200) * 59^k * 4503063781 * (fac (k-1) : Int) ≤
    100 * signedSum k * 197392088^k
""".replace('MINIMUM',str(m))
    for k in range(270,370):a+=f'theorem slot{k} : passes {k} := by unfold passes; decide +kernel\n'
    for k in range(270,370):a+=f'#print axioms slot{k}\n'
    a+='end Filter134.Dots\n'
    return a
if __name__=='__main__':
    # Machin interval suffices to certify the lower numerical multiplier.
    def arct(k):
        p=sum(F((-1)**j,(2*j+1)*k**(2*j+1)) for j in range(30))
        return p,p+F(1,61*k**61)
    assert 2*(16*arct(5)[0]-4*arct(239)[1])**2>F('19.7392088')
    p,y=transform(inputs(P('circle134')))
    values={k:floorK(k,dot(p,y,k)) for k in range(270,370)}
    m=min(values.values())
    print('PASS Gaussian integer scores, minimum in hundredths',m,'at',[k for k in values if values[k]==m])
    assert m>100
    for k in range(322,370):
        print(k,values[k])
    text=lean(p,y,m).encode('utf8')
    target=P('../lean/dots134/Dots134.lean')
    if '--write' in sys.argv:
        target.parent.mkdir(exist_ok=True)
        target.write_bytes(text)
    assert target.read_bytes()==text
    print('PASS 100 kernel test inputs',hashlib.sha256(text).hexdigest())

