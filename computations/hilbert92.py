'''Independent finite least squares diagnostic for Classical92.md.
Run python -B hilbert92.py with mpmath. Only the prescribed noise-free
Hilbert variant is tested. No assertion of a theorem for a free pole.
'''
from mpmath import mp
mp.dps=60
a=2-mp.sqrt(3)
count=0
err=mp.mpf(0)
for r in (mp.mpf('.01'),a,mp.mpf('.31'),mp.mpf('.5'),mp.mpf('.72'),mp.mpf('.999')):
    for N in range(2,9):
        values=[]
        for K in range(1,N+1):
            B=N-K
            def rows(w):
                x=[mp.mpf(1)]+w
                x.append(r**K*x[B])
                return mp.matrix([(x[i+1]+a*x[i])/
                    (mp.sqrt(1-r**(2*K)) if i>=B else 1) for i in range(N)])
            b=rows([0]*(N-1))
            cols=[rows([int(i==j) for i in range(N-1)])-b for j in range(N-1)]
            mat=mp.matrix([[col[i] for col in cols] for i in range(N)])
            sol,_=mp.qr_solve(mat,-b)
            val=mp.norm(rows(list(sol)))**2
            if r==a and K%2==0:
                exact=mp.mpf(0)
            else:
                L=(1-(-a*r)**K)/((r/a)**K-(-1)**K)
                exact=a**(2*N)*(1-a*a)/(L*L-a**(2*N))
            err=max(err,abs(val-exact)/(exact if exact else 1))
            count+=1
            values.append(val)
        wins=[k+1 for k,v in enumerate(values) if abs(v-min(values))<mp.mpf('1e-48')]
        want=list(range(2,N+1,2)) if r==a else ([1] if r>mp.mpf('.5') else
                 ([1,2] if r==mp.mpf('.5') else [2]))
        if wins!=want:raise ArithmeticError((N,r,wins,want))
if err>=mp.mpf('7e-59'):raise ArithmeticError(err)
print('PASS',count,'squared residuals, error below 7e-59, all predicted winner sets')
print('Maximum discrepancy',mp.nstr(err,7))
