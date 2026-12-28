"""Replay 106 with the production solver and re-evaluate the proof using independent row formulas."""
if not __debug__:raise RuntimeError("enable assertions")
def replay():
    from flint import arb as B,acb as C,acb_poly as P,ctx
    from pathlib import Path
    import fast122 as z
    j=106
    M,J=21000,2450
    chart=z.chartlib.chart(j,3540,z.chartlib.model())
    flow,data=z.setup(j,chart)
    y,T=data[3]
    path,_,_=flow(j,data,y,T,None,144)
    y,T=z.pairmid((y,T))
    for d in (195,349,640,1176,1176):
        y,T=z.sweep(j,flow.__globals__['start'],data,y,T,path,d)
    z.sweep(j,flow.__globals__['start'],data,y,T,path,1180,True)
    print('PASS new production sweep at 106',flush=True)
    # Fixed point in the equivalent equation v=M+Y+sigma log((1-exp(-h v))/h).
    ctx.dps=1260
    (eps,alpha,sig,h),A,U,_,refs,lin=data
    assert h.overlaps(-(1-eps).log())
    chi=alpha.tanh()
    def time(t):return M+y+sig*((-(-h*t).expm1()/h).log())
    v=C(M)
    for _ in range(400):v=time(v).mid()
    assert abs(v-M)<30 and abs(time(v)-v)<B("1e-1190")
    b=B(0,'2e-1190')
    arg=(h/(h*(v+C(b,b))).expm1()).sqrt()
    assert abs(arg)<B('.00724')
    for row,u in zip([A,U],path[M]):
        assert abs(P(row)(arg/B('.00724'))-u)<B('1e-1150')
    assert max(abs(y-refs[0][0]),abs(T-refs[0][1]))<B('2e-37')
    charge=B(0)
    for i in range(M,0,-1):
        d,t=path[i]
        w=1+d
        # e^(alpha*t) times reduced cosh and sinh. Evaluate +2 and -2
        # separately, including the delayed exponent in the time shift.
        g=(alpha*w).cosh()
        u=(alpha*w).sinh()/w
        if i<M:
            r=w*(2+chi-t)+G-(2+chi)
            s=(alpha*t).exp()*(g+(chi-t-2)*u)-F
            assert abs(r)+abs(s)<B('1e-1130'),i
            charge=charge.max(abs(r)+abs(s))
        G=w*(2-chi+t)-(2-chi)
        F=(alpha*(t-4)).exp()*(g+(chi-t+2)*u)
        assert d.is_exact() and t.is_exact()
        if i>=J:
            with ctx.workdps(65):
                x=(-1)**i*(h/(h*i).expm1()).sqrt()
                for p,l in zip((d,t),lin):
                    assert abs(p)<B('.054') and abs(p-l*x)<B('.009')
        if i<=J:
            for p,l in zip((d,t),refs[i]):assert abs(p-l)<B('2e-37')
    # Differentiate the reduced equation after width elimination.
    den=2+chi-T
    w=(2+chi-G)/den
    x=chi-T-2
    g=(alpha*w).cosh()
    u=(alpha*w).sinh()/w
    c=g+x*u
    e=(alpha*T).exp()
    d=e*(alpha*c-u+(alpha*w**2*u+x*(alpha*g-u))/den)
    assert abs(e*c-F)+abs(den*d)<B('1e-1120')
    q=h*(y-data[3][0])/(2*eps)
    for r,v in zip(Path('circle122/node-106.log').read_text().splitlines()[1:],(q.real,q.imag)):
        assert B(r.split(' ',3)[3]).contains(v+B(0,'1.4e-1108'))
    print('PASS independent row formulas, terminal equation and printed coordinates at 106')
    print('Maximum combined regular residual',charge.str(9))
if __name__=='__main__':replay()

