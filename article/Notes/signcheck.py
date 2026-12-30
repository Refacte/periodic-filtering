"""The 70 simple roots in the consequence of Theorem 55. Run beside modes.py."""
from itertools import combinations_with_replacement
from modes import Q, arb, arb_mat, ctx, Phase

if not __debug__:
    raise RuntimeError("Enable assertions")


def run():
    ctx.prec=1408
    ctx.cap=4
    n=576
    p=Phase()
    rows=[]
    indexes=[a for d in range(5) for a in combinations_with_replacement(range(4),d)]
    for i in range(n):
        t=(arb(2).log()*i/n).exp()
        u=p.row(t)
        vals=[]
        for a in indexes:
            z=arb(1)
            for j in a:
                z*=u[j]
            vals.append(z)
        rows.append(vals)
    ctx.prec=1376
    mat=arb_mat(rows)
    moments=[[arb(1)/n]*n]
    for j in range(1,289):
        angles=[arb.pi()*2*i*j/n for i in range(n)]
        moments.append([z.cos()/n for z in angles])
        moments.append([z.sin()/n for z in angles])
    block=arb_mat(moments[:70])*mat
    assert Q(4*10**112,22**(n-35))<Q(1,10**307)
    pad=arb(0,arb("1e-307").upper())
    for j in range(70):
        for k in range(70):
            block[j,k]+=pad

    # The midpoint of the inverse only proposes a preconditioner.
    e=arb_mat([[int(j==69)] for j in range(70)])
    ctx.prec=2800
    pre=block.mid().inv().mid()
    ctx.prec=1408
    err=arb_mat([[int(i==j) for j in range(70)] for i in range(70)])-pre*block
    assert all(sum(abs(err[i,k]) for k in range(70))<arb("1e-70") for i in range(70))
    c=pre*e
    assert all(abs(c[i,0])<arb("1e232") for i in range(70))
    for i in range(70):
        c[i,0]+=arb(0,arb("2e162").upper())
    mag=sum(abs(c[i,0]) for i in range(70))
    assert mag<arb("2e232")

    # Skip the free sine at frequency 35. Multiply moments before coefficients.
    high=(arb_mat(moments[71:])*mat)*c
    assert high.nrows()==506
    extra=(arb(4*10**112)/22**288)*mag
    total=sum((abs(high[j,0])+extra)*(36+j//2) for j in range(506))
    assert total<arb(".000105")
    assert Q(8*289*10**344,22**289)<Q(1,10**39)
    print("Coefficient norm",mag.str(22))
    print("Weighted sum through 288",total.str(22))
    print("PASS frequency 35 dominance, exactly 70 simple zeros")


if __name__=="__main__":
    run()
