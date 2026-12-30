"""Verify compressed windows for a bank of positive exponential poles.
All positions are absolute except local box keys. Use rational strings.
A ValueError means that the proposed proof did not certify an answer.
"""
from locate import ball,check,screen,terms,parse,signs,constants,Q
from flint import arb,ctx
from functools import lru_cache
from pathlib import Path
import json

def prepare(poles):
    rows=terms(parse(poles))
    @lru_cache(None)
    def m(i):
        check(type(i) is int and i>=0,'moment index')
        v=sum(c*(-t*i).exp() for t,a,c in rows)
        check(v>0 and v.is_finite(),'moment precision')
        return v
    def rho(i):
        return m(i+1)/m(i)
    def quick(i):
        return i%2==1 and 2400*rho(i-1)<=1
    def rule(i):
        if i%2:return 'odd'
        j=2 if i==3 else max(1,i-2)
        if m(j-1)/m(j)*(5*rho(i))**4 <= ball('1.75'):return 'arc'
        return None
    s=screen(poles,ctx.prec)
    rejected={i:rule(i) for i in s['candidates']}
    kept=[i for i in s['candidates'] if not rejected[i]]
    s['excluded']={i:v for i,v in rejected.items() if v}
    s['retained']=kept
    return rows,rho,quick,s

def verify_window(rows,rho,quick,kept,w,steps):
    b,n=w['start'],w['length']
    check(type(b) is int and b>=0 and type(n) is int and n>=5,'bad window')
    # The first pole at b defines the common height unit.
    unit=rows[0][1]*(-rows[0][0]*b).exp()
    check(unit>0 and unit.is_finite(),'unit')
    cur=[(t,a*(-t*b).exp()/unit,c*(-t*b).exp()/unit) for t,a,c in rows]
    K,m,M,p=constants(cur,n)
    check(b not in kept and b+n not in kept,'endpoint may carry a multiplier')
    if b:
        check(quick(b),'unproved left force')
        boundary=16*rho(b-1)
    else:boundary=arb(0)
    C={i-b for i in kept if b<i<b+n}
    check(C and all(type(i) is int for i in w['active']),'empty or invalid')
    I=set(w['active'])
    check(I<=C and len(I)==len(w['active']) and all(i+1 not in I for i in I),'activity')
    low,high={},{}
    free=[i for i in range(n+1) if i not in I]
    unknown=free[int(b==0):-1]
    if not b:low[0]=high[0]=arb(0)
    for j in unknown:
        a,z=w['bounds'][str(j)]
        low[j],high[j]=ball(a),ball(z)
        check(low[j].is_finite() and high[j].is_finite() and low[j]<high[j],'bounds')
    if w.get('tail')=='slow':
        check(p[n]>ball('.98')*p[n-4],'tail')
        low[n],high[n]=arb(0),ball('.16')*p[n]
    else:
        low[n],high[n]=-m[n-1],2*m[n]
    slope=arb(0)
    if w.get('affine',False):
        check(b>=3,'missing preceding pair')
        L=1+rows[-1][0]
        h=b-1
        q=rho(h)
        G=16*rho(h-2)
        check(16*L*L*q<=ball('1e-6'),'affine rate test')
        T=(32*L*G**2).root(3)
        boundary=T*T+25*q*q+(6*q)**4+10*q/(1-5*q)*(10*q+6*L*T+200*L*L*q*q)
        prev=sum(c*t.exp() for t,a,c in cur)
        slope=2/prev
    def expand(x):
        return x | {j:(x[j-1]+x[j+1]-M[j])/2 for j in I}
    def evaluate(x,flux):
        ab=[signs(K[j],x[j],x[j+1],steps) for j in range(n)]
        return {j:ab[j][0]+(ab[j-1][1] if j else flux+slope*x[0]-ball('1/2'))
                for j in range(int(b==0),n)}
    for flip in [0,1]:
        f=evaluate(expand({j:(high if (l+flip)%2 else low)[j]
                           for l,j in enumerate(free)}),-boundary if flip and w.get("affine",False) else (arb(0) if flip else boundary))
        for l,j in enumerate(unknown,int(b==0)):
            g=f[j]+sum(f[i]/2 for i in [j-1,j+1] if i in I)
            check(g>0 if (l+flip)%2 else g<0,('face',b+j,flip,str(g)))
    lo,hi=expand(low),expand(high)
    for i in C-I:
        check(M[i]+2*lo[i]-hi[i-1]-hi[i+1]>0,('slack',b+i))
    depths={}
    for i in sorted(I):
        def grad(x):
            return (signs(K[i-1],x[i-1],x[i],steps)[1]+signs(K[i],x[i],x[i+1],steps)[0])/2
        a,z=grad(lo),grad(hi)
        check(a>0,('multiplier',b+i))
        depths[b+i]=a.union(z)
    return {b+i for i in C},depths,boundary

def verify_gap(poles,windows,width='0',bits=320,steps=120):
    """Return complete strict decisions or identify unresolved threshold tests."""
    old=ctx.prec
    try:
        check(Q(str(width))>=0,'negative width')
        ctx.prec=bits
        rows,rho,quick,s=prepare(list(poles))
        todo=set(s['retained'])
        depths={}
        ends=[]
        for w in windows:
            domain,values,bound=verify_window(rows,rho,quick,s['retained'],w,steps)
            check(domain<=todo,'duplicate candidate')
            todo-=domain
            depths.update(values)
            ends.append(dict(start=w['start'],length=w['length'],affine=w.get("affine",False),force_bound=bound.str(12)))
        # Direct local lower bound using the compressed left moment.
        def p(t):
            return sum(a*(-r*t).exp() for r,a,c in rows)
        pairs={}
        for j in sorted(todo):
            q=rho(j-2)
            check(2400*q<=1,('need a box',j))
            lower=(p(j+2)/(256*p(j-ball('1/16'))))**4-16*q
            upper=(6*rho(j))**4
            if upper>ball('.000685'):upper=ball('.000685')
            check(lower>0 and lower<=upper,('need a box',j))
            pairs[j]=[lower,upper]
        check(set(pairs)==todo and not todo.intersection(depths),'coverage')
        D=ball(width)
        return dict(s,windows=ends,direct={j:[l.str(14),u.str(14)] for j,(l,u) in pairs.items()},depths={j:v.str(18) for j,v in depths.items()},
            required=sorted([j for j,v in depths.items() if v>D]+[j for j,(l,u) in pairs.items() if l>D]),
            unresolved=sorted([j for j,v in depths.items() if not (v>D or v<=D)]+[j for j,(l,u) in pairs.items() if not(l>D or u<=D)]))
    finally:ctx.prec=old

if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--input',default=str(Path(__file__).with_name('remote.json')))
    ap.add_argument('--width',default='0')
    ap.add_argument('--case',type=int,default=1)
    a=ap.parse_args()
    cases=json.loads(Path(a.input).read_text('utf8'),parse_float=str)
    check(1<=a.case<=len(cases),'case index')
    d=cases[a.case-1]
    print(json.dumps(verify_gap(d['poles'],d['windows'],a.width),indent=2))
