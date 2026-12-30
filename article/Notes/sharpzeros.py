"""Sharp zero counts for the four profiles in Theorem 55. Run beside modes.py.

The analytic allowances, monomial order and test functions follow Theorem 55.
The sample shift, orbit length, degree, working precision, interval solves
and zero test are separate from the earlier certificate.
"""
from itertools import combinations_with_replacement
from math import comb
from fractions import Fraction as Q

from modes import Phase, arb, arb_mat, ctx

if not __debug__:
    raise RuntimeError('Enable assertions')

n=770
bound=385

def compute():
    ctx.cap=4
    ctx.prec=1792
    p=Phase(172,12288)
    rows=[]
    words=[w for d in range(5) for w in combinations_with_replacement(range(4),d)]
    for i in range(n):
        t=(arb(2).log()*(2*i+1)/(2*n)).exp()
        x=p.row(t)
        row=[]
        for w in words:
            y=arb(1)
            for k in w:y*=x[k]
            row.append(y)
        rows.append(row)
    assert len(words)==70 and n==2*bound
    M=arb_mat(rows)
    print("samples ready",flush=True)
    # Reuse odd multiples, including the origin for index zero.
    phi=[arb.pi()*i/n for i in range(2*n)]
    C=[x.cos()/n for x in phi]
    S=[x.sin()/n for x in phi]
    out=[]
    for k in range(bound+1):
        out.append([C[(2*i+1)*k%(2*n)] for i in range(n)])
        if k:out.append([S[(2*i+1)*k%(2*n)] for i in range(n)])
    A=arb_mat(out)*M
    for i in range(A.nrows()):
        pad=arb(0,(arb(4*10**112)/22**(n-(i+1)//2)).upper())
        for j in range(70):A[i,j]+=pad
    return A


def calc(A,deg):
    size=comb(4+deg,4)
    K=size//2
    D=2*K+1
    R=arb(11)/10
    w=[comb(D,K+1-(i+1)//2) for i in range(size)]
    core=arb_mat([[A[i,j] for j in range(size)] for i in range(size)])
    det=core.det()
    lo,hi=[("-1.112e-49","-1.111e-49"),
           ("4.063e-411","4.064e-411"),
           ("-2.139e-2111","-2.138e-2111"),
           ("3.223e-8151","3.224e-8151")][deg-1]
    assert arb(lo)<det<arb(hi)
    print("degree",deg,"determinant",det.str(16),flush=True)
    # Skip the unprescribed final sine if size is even.
    tail=arb_mat([[A[i,j] for j in range(size)] for i in range(D,A.nrows())])
    # Enclose all the rows of tail * core^(-1) directly by a transposed
    # interval LU solve. No approximate inverse or midpoint preconditioner.
    Z=core.transpose().solve(tail.transpose(),algorithm='lu').transpose()
    assert Z.nrows()==2*(bound-K)
    loss=arb(0)
    for k in range(K+1,bound+1):
        i=2*(k-K-1)
        pair=sum(w[j]*(abs(Z[i,j])+abs(Z[i+1,j])) for j in range(size))
        loss+=2*comb(2*D+k-K-2,k-K-1)*R**(K+k)*pair
    # Weighted entry sum of the inverse for the remaining analytic tail.
    eye=arb_mat([[int(i==j) for j in range(size)] for i in range(size)])
    X=core.solve(eye,algorithm='lu')
    norm=sum(w[j]*abs(X[i,j]) for i in range(size) for j in range(size))
    assert norm<arb('1e234')
    k=bound+1
    assert Q(11,220)*Q(2*D+k-K-1,k-K)<Q(1,2)
    rem=4*arb(10)**346*comb(2*D+k-K-2,k-K-1)*R**(K+k)/22**k
    assert rem<arb('1e-26')
    assert loss<arb(['.000102','.000651','.041','.36'][deg-1])
    print("weighted inverse",norm.str(14),"finite bound",loss.str(14),
          "infinite tail",rem.str(8),flush=True)
    if deg==4:
        # The witness of Theorem 55 is the final column in moment coordinates.
        mag=sum(abs(X[i,size-1]) for i in range(size))
        assert mag<arb("2e232")
        slope=sum((i//2+K+1)*abs(Z[i,size-1]) for i in range(Z.nrows()))
        assert slope<arb(".000105")
        assert Q(8*k*10**344,22**k)<Q(1,10**169)
        print("witness coefficient norm",mag.str(22),"slope",slope.str(22))



def partner(A):
    # The top sine has no coordinate among the 70 independent moments.
    core=arb_mat([[A[i,j] for j in range(70)] for i in range(70)])
    rest=arb_mat([[A[i,j] for j in range(70)] for i in range(70,A.nrows())])
    rows=core.transpose().solve(rest.transpose(),algorithm='lu').transpose()
    gamma=rows[0,69]
    assert arb(".49455667943618457861")<gamma<arb(".49455667943618457862")
    w=[comb(70,35-(i+1)//2) for i in range(70)]
    defect=sum(w[i]*abs(rows[0,i]) for i in range(69))
    assert defect<arb(".00024")
    loss=arb(0)
    for k in range(36,bound+1):
        idx=2*k-71
        val=sum(w[i]*(abs(rows[idx,i])+abs(rows[idx+1,i])) for i in range(70))
        loss+=2*comb(139+k-35,k-35)*val
    assert loss<arb('.000816')
    # The new coordinate weights are smaller than the old ones.
    assert all(w[i]<=comb(71,36-(i+1)//2) for i in range(70))
    k=386
    assert Q(140+k-35,k-35+1)/22<Q(1,2)
    assert Q(4*10**346*comb(139+k-35,k-35),22**k)<Q(1,10**26)
    assert Q(2*(817+240),1000000-817)<Q(212,100000)
    assert 2*(arb.pi()*35/100000).sin()>arb('.00212')
    mid=gamma.atan()/arb.pi()
    print("partner sine ratio",gamma.str(24),"phase",mid.str(22))
    print("partner defect",defect.str(22),"finite loss",loss.str(22))


def check(A):
    assert A.nrows()==771 and A.ncols()==70
    # The same absolute tail bound works for all normalized derivatives.
    assert (Q(387,386)**68)/22 < Q(1,2)
    err=arb(0,(8*arb(10)**112*(arb(386)/35)**68/22**386).upper())
    for extra in [0,1]:
        rows=[]
        for row in range(69):
            shifted=(row==68 and extra==1)
            j=0 if shifted else row
            u=[arb(0)]*771
            for k in range(1,386):
                sign=-1 if shifted and k%2 else 1
                u[2*k-1+j%2]=2*sign*(arb(k)/35)**j
            if j==0:u[0]=arb(1)
            rows.append(u)
        u=[arb(0)]*771
        u[69]=arb(1)
        rows.append(u)
        F=arb_mat(rows)*A
        for i in range(69):
            for j in range(70):F[i,j]+=err
        points=(1461899,1461900) if extra==0 else (6461901,6461902)
        tests=[]
        for t in points:
            angle=arb.pi()*2*t/10**7
            row=[arb(1)]
            for k in range(1,386):
                row.extend([2*(angle*k).cos(),2*(angle*k).sin()])
            tests.append(row)
        B=arb_mat(tests)*A
        for i in range(2):
            for j in range(70):B[i,j]+=err
        y=F.transpose().solve(B.transpose(),algorithm='lu')
        a,b=y[69,0],y[69,1]
        assert (a<0<b if extra else a>0>b)
        print("test points in units 1e-7",points,"values",a.str(16),b.str(16))


if __name__=='__main__':
    A=compute()
    for d in range(1,5):
        calc(A,d)
    partner(A)
    check(A)
    print("PASS sharp zero counts 4, 14, 34, 70, independent last-column and partner checks")
