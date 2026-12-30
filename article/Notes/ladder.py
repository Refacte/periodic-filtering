"""Exact weighted coefficients. Python 3.10+, assertions on. Theorem 57."""
from functools import lru_cache
from bridge import exact

def forcing(m):
    # S[w] clears coefficients of E of weight w. Compute the scalar series
    # first with one common factorial, then change to the local row scales.
    S=[1]
    for w in range(1,m+2):
        S.append(S[-1]*4*w*(2*w-1))
    alpha=[S[-1]]
    for i in range(1,m+2):
        alpha.append(sum((1 if k%2 else -1)*exact(alpha[i-k],k+1)
                         for k in range(1,i+1)))
    alpha=[exact(v,S[-1]//S[i]) for i,v in enumerate(alpha)]
    e=[[0]]
    for w in range(1,m+2):
        v=[]
        d=4*w*(2*w-1)
        for j in range((w+1)//2):
            i=w-2*j
            a=0
            if i==1:a=4*alpha[w]-2*d*alpha[w-1]
            if i==2:a=2*d*alpha[w-1]
            if j%2:a=-a
            if i>=2:a-=4*(i-1)*d*e[w-1][j]
            if i>=3 or j:
                dd=d*4*(w-1)*(2*w-3)
                if i>=3:a-=(i-2)*dd*e[w-2][j]
                if j:a-=i*dd*e[w-2][j-1]
            v.append(exact(a,4*i))
        e.append(v)
    return S[2:],e[2:]

def quotient(row):
    val=0
    z=[]
    for a in row:
        val=2*a-val
        z.append(val)
    return z

@lru_cache(maxsize=1)
def table(m):
    if not __debug__:raise RuntimeError("enable assertions")
    if not isinstance(m,int) or m<7:raise ValueError("integer order >=7")
    den,src=forcing(m)
    prev=[]
    rows=[]
    for n,row in enumerate(src):
        z=quotient(row)
        if n%2:assert z.pop()==0
        cur=[None]
        # One column for each shift. The diagonal scaling cancels all
        # long multiplications and divisions inside the cubic loop.
        for s in range(1,n//2+1):
            f=2*(n+2)*(2*n+3)
            i=n-2*s+1
            cur.append([exact(prev[s-1][j]*(f*(i-2*j)),s+1) for j in range((i+1)//2)])
        # Horner in 1+Z. Entry j tracks the parameter exponent.
        carry=[0]*(len(z)+1)
        for s in range(n//2,0,-1):
            v=cur[s]
            for j,t in enumerate(v):carry[j]+=t
            for j in range(len(v),0,-1):carry[j]+=carry[j-1]
        cur[0]=tuple(a-c for a,c in zip(z,carry))
        rows.append(cur[0])
        prev=cur
    return tuple(den),tuple(rows)

def coefficients(m,D,method=table):
    den,rows=method(m)
    terms=[[0]*(m+1-2*j) for j in range((m+1)//2)]
    for n,row in enumerate(rows):
        f=den[n]*m**(n+1)
        for j,q in enumerate(row):
            i=n+1-2*j
            terms[j][i]=(q<<D)//(i*f)
    return terms

if __name__=='__main__':
    from bridge import table as old,coefficients as scaled
    for m in (7,8,9,24,31,52,80,129,160):
        d,u=table(m)
        assert old(m)==(d,u)
        assert coefficients(m,m+71)==scaled(m,m+71)
        print(m,sum(map(len,u)),max(abs(z).bit_length() for row in u for z in row))
    print('PASS exact ladder and all signed grid entries')

