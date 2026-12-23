'''Turn untrusted limiting heights into actual rational one-state filters.
Recheck their finite positive rate H and compare with two bounds for R.'''
import json
from pathlib import Path
from assembled84 import *
from verify84 import decimal

def lift(k,lam,p=388):
    lam=parse(lam);check(lam>0)
    t=1<<p
    def dy(v):return F(round(t*v),t)
    Q=[F(float.fromhex(v)) for v in json.loads(Path('cases84','lift'+str(k)+'.json').read_text())]
    check(len(Q)==k+2 and Q[0]==Q[-1]==0)
    # On [j,j+1], the sampled polygon of the infinite rule would have
    # nodal values exp(-lambda*j)*(1/lambda-lambda*height[j]).
    M=5*k+1;U=F(0);A=[1/lam]
    q=dy(swift(Box(lam),p+32).l)
    check(0<q<1)
    for j in range(1,M+1):
        s=max(0,min(j-4*k,k))
        if j>=4*k:U+=Q[j-4*k]
        u=F(s,k)
        z=F(3,32)*(1-u**3*(10-15*u+6*u*u))+U
        A.append(dy(swift(Box(lam*j),p+32).l*(1/lam-lam*z)))
    # At M-1 and M the terminal height factor equals sum Q. Extend
    # the polygon from M by q. Its slope jumps enforce both moments.
    A.append(A[-1]*q)
    now=[1+A[1]-A[0]]+[A[j-1]-2*A[j]+A[j+1] for j in range(1,M+1)]
    tail=[(q,[A[M]*(1-q)**2])]
    return now,tail

def test(k):
    l=F(1,10**20)
    b=[(F(1),l)]
    n,t=lift(k,l)
    y,_,calls=evaluate([0],0,b,n,t,p=392,depth=31,eps=F(1,10**18))
    left=lower([0],0,b,[(0,0),(0,0)],392)
    right=F(1,32)+7*l/12
    assert 0<left<=right<y.l
    lo=k**4*(y.l/right-1)
    hi=k**4*(y.r/left-1)
    assert hi-lo<F(1,100)
    print(k,decimal(lo,n=8),decimal(hi,True,n=8),decimal(y.r/left-1,True,n=16),calls,flush=True)

if __name__=='__main__':
    print('k scaled_low scaled_high unscaled_upper panels')
    for k in (8,16,32,64,128,256,512):test(k)
    print('PASS seven assembled brackets for exact rational rules at lambda=1e-20')
