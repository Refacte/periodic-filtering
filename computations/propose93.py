'''High precision proposals. No numerical library is trusted by the checker.
Run python -B propose93.py > proposals93.json (UTF-8).'''
import json
from tiecheck91 import model,mp
mp.dps=108
def ratio(l):
    r,q,_=model(l)
    u=1/(2*(1+mp.sqrt(r)))
    a=b=0
    for w in (u,u+mp.mpf('.5')):
        g=2/abs((1-r)*(1/l**2-q)-mp.exp(-l*w)/l)
        a+=g*w*(1-w)
        b+=g*((1-w)**2+r*w*w)
    return b/a
def fix(x):
    return int(mp.nint(x*10**90))
def arr(xs):
    return list(map(fix,xs))
l0=mp.findroot(lambda x:ratio(x)-2,(1,mp.mpf('1.3')))
r0,q0,opt=model(l0)
_,ref=opt(184,0,False,0)
def propose(N,which):
    e=ref[N-1]-q0
    if which=='tie':l=l0
    elif which=='split':l=l0-20*e
    else:
        fr=which=='free'
        def gap(l):
            r,q,op=model(l)
            a,b=(op(N,k,fr,157,ref)[0] for k in (1,2))
            return (b-a)/(l*r**N*e**2)
        sig=mp.mpf('-14.979339599325839') if fr else mp.mpf('-26.49120461661254')
        a=l0+sig*e
        b=a+e**2*10000
        fa=gap(a)
        for i in range(6):
            fb=gap(b)
            if abs(fb)<mp.mpf('1e-44'):break
            a,b,fa=b,b-fb*(b-a)/(fb-fa),fb
        l=b
    r,q,op=model(l)
    _,seed=op(184,0,False,0)
    row={'N':N,'kind':which,'lambda':fix(l),'ref':arr(seed+[q])}
    for fr in (False,True):
        for k in (1,2):
            _,x=op(N,k,fr,157,seed)
            row[('f' if fr else 'p')+str(k)]=arr(x)
    return row
if __name__=='__main__':
    print('[')
    first=True
    for N in (24,25):
        for label in ['tie','split','prescribed','free']:
            if not first:print(',')
            print(json.dumps(propose(N,label),separators=(',',':')),end='',flush=True)
            first=False
    print(']')
