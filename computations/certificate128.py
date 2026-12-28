"""Reconstruct the Lean rows as polynomials. Independent of the generator."""
import ast,re,math
from pathlib import Path
from fractions import Fraction as Q
if not __debug__: raise ValueError
def passes(X,a):
    if not a or a[-1][0]<=0:return False
    w=[0]*(len(a)+2)
    for i,(c,q,l,h) in enumerate(a):
        if q<0 or h<l:return False
        for k,u in enumerate([X*X,-2000*X,1000000]):w[i+k]+=u*q
    if w!=[r[0] for r in a]+[0,0]:return False
    corner=[h if c>=0 else l for c,q,l,h in a]
    value=sum(r[0]*t for r,t in zip(a,corner))
    return value<0 and value**2*100000**2>100008**2*10**18*sum(r[0]**2 for r in a)
def margin(a):
    return Q(sum(max(c*l,c*h) for c,q,l,h in a)**2,10**18*sum(c*c for c,*_ in a))
t=0
for X,last in ((1091,325),(1063,316),(1082,325),(1056,316)):
    data=Path('../lean/Proof%dv127.lean'%X).read_text()
    lists=re.findall(r'def b'+str(X)+r'_(\d+) : List Row := (\[.*?\])',data,re.S)
    assert list(map(lambda z:int(z[0]),lists))==list(range(249,last+1))
    assert re.findall('b%d_'%X+r'(\d+)',re.sub('def [^\\n]*','',data))==[r[0] for r in lists]
    gaps=[]
    for k,s in lists:
        m=int(k); d=(m-228+m%2)//2
        a=ast.literal_eval(s)
        assert len(a)==d+1 and passes(X,a)
        assert all(q>0 for c,q,l,h in a[:-2])
        assert all(c==l==h==0 for c,q,l,h in a[11:-1])
        assert all(l<h for c,q,l,h in a[:11]+a[-1:])
        assert all(q==0 for c,q,l,h in a[-2:])
        assert not passes(X,a[:-1]) and not passes(X+1,a)
        for i in (0,10,d-2,d-1,d):
            c,q,l,h=a[i]
            for b in ((c+1,q,l,h),(c,q+1,l,h),(c,q,h+1,h)):
                assert not passes(X,a[:i]+[b]+a[i+1:])
        gaps.append((margin(a),m))
        t+=1
    g,n=min(gaps)
    z=math.isqrt(g.numerator*10**24//g.denominator)
    assert Q(z,10**12)**2<=g<Q(z+1,10**12)**2
    print('PASS',X,len(gaps),'minimum at',n,'normalized x 1e12 in',z,z+1)
assert t==290
print('PASS',t,'lists,',17*t,'negative controls')
