"""Uniform family of terminal coefficients, t = m*epsilon/(2*pi)."""
from recover119 import get,rescale,B,S,ctx,K
def kernels():
    ctx.prec=1650;ctx.cap=K+1
    tau=2*B.pi()
    E=S([1])
    a=B(1)
    for j in range(1,K+1):
        a=a*tau/(j+1)
        E[j]=a
    L=E.log()-S([0,tau])
    root=E.rsqrt()
    assert all((root[j]*(-1 if j%4<2 else 1)>0 if j else root[0]>0) for j in range(K+1))
    ctx.prec=196
    return L,root
def hull(a,b):return B(a).union(B(b))
def enclose(lo,hi,data,base,pr=False,odd=False,*,coefficients=False,attempts=6):
    y,sigma,rows=data
    L,root=base
    q=hull(lo,hi)
    d=hull(lo.sqrt(),hi.sqrt())
    lm=hull(-lo*lo.log() if lo>0 else 0,-hi*hi.log())
    l=q*(2*B.pi())
    Y=rescale(y,l);sig=rescale(sigma,65536*l)
    ctx.cap=K+1
    e=S([0]+[l**(i-1)/i for i in range(1,K+1)])
    def op(p):
        return 1+q*Y+sig*(lm+q*(p.log()+L(e*p)))
    p=S([1])
    for j in range(9):
        p=op(p)
    ok=False
    for j in range(attempts):
        p=S([B(v.mid(),v.rad()*B('1.02')+B('1e-17')) for v in [p[i] for i in range(K+1)]])
        t=op(p)
        if all(p[i].contains(t[i]) for i in range(K+1)):
            ok=True;break
        p=t
    if not ok:
        if pr:print("bad closure",p[0].str(6),p[K].str(6))
        return False
    assert abs(p[0]-1)<B('.005')
    ss=p.rsqrt()*root(e*p)
    s=(-d if odd else d)*ss
    assert p.prec>K and t.prec>K and e.prec>K and ss.prec>K
    fail=[]
    output=[]
    for row in rows:
        g=S([])
        for z in row[:0:-1]:g=g*s+rescale(z,65536*l)
        vals=g*ss
        assert vals.prec>K
        output.append(vals)
        if pr:print('coeff',vals[0].str(6),vals[1].str(6),vals[228].str(6),vals[229].str(6))
        for k in range(230):
            if not (vals[k]*(-1 if k>0 and k%4<2 else 1)>B('.00001')):fail.append(k)
    if odd or coefficients:return output
    if pr:print("fails",len(fail),fail[:5])
    return not fail
def cover(data,base):
    # Closed intervals in d=sqrt(13100/m) give exact dyadic common endpoints.
    todo=[(0,1)]
    bounds=[]
    while todo:
        k,n=todo.pop()
        a=B(k)**2/(13100*n*n);b=B(k+1)**2/(13100*n*n)
        if enclose(a,b,data,base):
            bounds.append((k,n))
        else:
            assert n<512,(k,n)
            todo.extend([(2*k+1,2*n),(2*k,2*n)])
    print("even dyadic cover",len(bounds),max(n for k,n in bounds))
    print(",".join(str(k)+"/"+str(n) for k,n in bounds))
def uniform():
    m=13100
    r=B(5)/m
    assert r < B(2)**(-11)
    assert 3+2*(B(m).log()-B('.995').log()+16)<B('.005')*m
    assert (B('5.04').exp()*24)/(B('1.99')*m)<B('.15')
    assert 8/B('.995')<9
    H=B(2)*(100*r)**63/(1-100*r)
    delta=(B('1e-36')+H*27)/B('.998')
    assert 3/B(m).sqrt()<B('.027')
    # Each positive spatial degree supplies a factor at least m^(-1/2).
    omit=B(m).sqrt()*B('.207')*((r/B('.007'))**63+B('.625')**270)/(1-r/B('.007'))
    err=(omit+75*delta)*(2*B.pi()/5)**229
    tube=3*B('1e9')*m*B(m).sqrt()*(B('1.187')/(B('.038')*B(m).sqrt()))**642*(2*B.pi()*4096/2450)**229
    assert err+tube<B('1e-11')
    print("PASS uniform comparison",err.str(7),tube.str(7))
if __name__=='__main__':
    data=get()
    base=kernels()
    uniform()
    cover(data,base)
    for m,sign in [(13101,-1),(131001,1),(131000001,-1)]:
        q=1/B(m)
        a,t=enclose(q,q,data,base,False,True)
        assert sign*t[228]>B('.0002') and a[228]<B('-.0002')
        assert sign*t[228]>{13101:B('.002'),131001:B('.00027'),131000001:B('.00036')}[m]
        print('odd normalized',m,'index 228',a[228].str(10),t[228].str(10))
