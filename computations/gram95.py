from fractions import Fraction as F
from math import prod

count = shifts = 0
for s, z in [(F(2,3),-F(1,2)), (F(8,9),-F(9,10)), (F(1,9),-F(18,19))]:
    xi = -s*z
    def inner(p,q):
        a,u = p
        b,w = q
        x = a*b
        A,B = (a,a+xi) if u else (a+xi,0)
        C,D = (b,b+xi) if w else (b+xi,0)
        return ((1-xi**2)*(1-u)*(1-w) + A*C/(1-x)
                + (A*D+B*C)*x/(1-x)**2 + B*D*x*(1+x)/(1-x)**3)
    for seq in [(0,1,2,3,4,5),(0,1,4,6,7,12)]:
        nodes = [s*z**i for i in seq]
        for d in range(1,len(nodes)):
            h = nodes[d]
            t = (h,0)
            gamma = F(1) if d == 1 else F((-1)**d*17,9)
            for mask in range(1<<d):
                H = nodes[:d]
                m = [1+((mask>>j)&1) for j in range(d)]
                J = [j for j in range(d) if m[j]==2]
                W = [(a,u) for j,a in enumerate(H) for u in range(m[j])]
                b = [-gamma*inner(i,t) for i in W]
                G = [[inner(i,j) for j in W]+[v] for i,v in zip(W,b)]
                for j,row in enumerate(G):
                    assert row[j] > 0
                    row[:] = [v/row[j] for v in row]
                    for i,c in enumerate(G):
                        if i != j:
                            c[:] = [u-c[j]*v for u,v in zip(c,row)]
                sol = [row[-1] for row in G]
                cost = gamma**2*inner(t,t)-sum(x*y for x,y in zip(sol,b))
                def bl(a,x):
                    return (x-a)/(1-a*x)
                scale = gamma*(1+xi*h)*prod(bl(a,h)**k for a,k in zip(H,m))
                assert cost == scale**2/(1-h*h) and cost > 0
                for j in range(d):
                    a = H[j]
                    w = 1/a
                    R = scale*(w-a)**m[j]/(1-h*w)
                    R *= prod(bl(u,w)**p for u,p in zip(H,m) if u!=a)
                    if j in J:
                        displacement = R/(1+xi*a)
                        assert sol[W.index((a,1))] == displacement != 0
                        flips = sum(1 for l in range(j+1,d) if m[l]==1 and H[l]*a > 0)
                        assert displacement*gamma*(-1)**flips > 0
                        if len(J)==d:
                            assert displacement*gamma > 0
                        shifts += 1
                        logder = (2/(w-a)+h/(1-h*w)
                                  +sum(p*(1/(w-u)+u/(1-u*w))
                                       for u,p in zip(H,m) if u!=a))
                        amp = (-R*logder/a+displacement)/(1+xi*a)
                    else:
                        amp = R/(1+xi*a)
                    assert sol[W.index((a,0))] == amp
                count += 1
print(count, "exact Gram problems,", shifts, "free pole shifts")
