# Clipping at 3/2000 for the septic taper

This argument strengthens \(1/625\) using the same hypotheses. Its scalar inequalities are checked with rational arithmetic in taper1500.py.

**Theorem.** Let \(k\ge1\) be an integer, \(N=5k\), and
\[
 p(x)=\rho(x)\left[1-F((x-4k)/k)\right],\qquad
 F(v)=35v^4-84v^5+70v^6-20v^7
\]
with the constant extensions of \(F\) outside \([0,1]\). Assume that \(\rho\) is continuous, convex, nonincreasing and positive on \([0,N)\), with a continuous extension to \(N\). Then
\[
 C_D(p)=C_{\min(D,3/2000)}(p)\quad(D\ge0).
\]
Every depressed sample of the maximizing witness has depth strictly less than \(3/2000\). This is a sufficient bound. Sharpness for this class remains open.

Use the minimizing kernel \(K\), its heights \(x_j\), the witness samples \(z_j\), and the left and right sign integrals \(A_j,B_j\) as in Monotone.md. Recall that \(B_{j-1}+A_j=z_{j-1}+z_{j+1}-2z_j\), that \(x_j\ge0\) implies \(z_j=0\), and that the monotone theorem gives \(z_j>-0.0017\).

**The first cell after a depression.** Suppose knot \(i\) has depth \(d\ge3/2000\). Put \(s=i+1\), \(q=p(s)>0\), \(u=b(2-a)\), where \(a,b\) are the positive arc lengths on the two cells incident on \(i\). The monotone proof gives \(x_s\ge qu/2\), \(a<1-\sqrt d\) and \(b>\sqrt{2\sqrt d+d}\). In particular
\[
 \sqrt d>0.03872,\qquad b>0.28095,\qquad u>0.29182 .
\]
The argument in Monotone.md excluding \(x_{s+1}<0\) uses only \(b>0.28\) at that step. Thus \(Y=x_{s+1}/q\ge0\) and \(z_{s+1}=0\), also at the endpoint. Because \(B_{s-1}=1/2-(1-b)^2\), the identity \(A_s+B_{s-1}=-d\) excludes a wholly nonnegative cell. Strict convexity therefore gives an initial positive arc of length \(t\) and a terminal one of length \(e\), with \(e=0\) when \(Y=0\). Integrating the sign,
\[
 2t-t^2+e^2=(1-b)^2-d,\qquad B_s=-1/2+t^2+2e-e^2.
\]
Consequently \(t<0.304\).

Write \(E(v)=1-p(s+v)/q\) wherever defined for \(v\ge0\). At the first crossing the unit-cell Green formula gives
\[
 (1-t)x_s/q+tY=\int_0^1G(t,v)(1-E(v))\,dv,\quad
 G(t,v)=\min(t,v)(1-\max(t,v)).
\]
Since \(\int G(t,v)\,dv=t(1-t)/2\), using just \(v\ge0.31\) for the loss term gives \(u\le t\) and
\[
 Y+I<0.015,\qquad
 I=\int_{0.31}^1(1-v)E(v)\,dv.
\]
Indeed the upper bound \((t-u)(1-t)/(2t)\) is \(<0.015\). Retaining this joint bound will matter below.

**Persistence over the second cell.** For a function \(h\) write
\[
 I(h)=\int_{0.31}^1(1-v)h(v)\,dv,\qquad
 L(h)=\int_0^1(1-v)h(1+v)\,dv,
\]
so \(I=I(E)\). Write \(E=T+(1-T)R\) for the relative taper and raw density losses
\[
 T(v)=1-w(s+v)/w(s),\qquad R(v)=1-\rho(s+v)/\rho(s),
 \quad w(x)=1-F((x-4k)/k).
\]
They are nonnegative and nondecreasing. By concavity \(R(v)/v\) is nonincreasing. More generally if \(h/H\) is nonincreasing on \(0<v\le2\) with \(H>0\) there, comparison to \(h(1)/H(1)\) gives
\[
 h(1)\le H(1)I(h)/I(H),\qquad L(h)\le L(H)I(h)/I(H).
\]
Use the first inequality alone until the next full cell is available.

First \(s+1<N\). For \(s<4k\) this follows by integrality. Otherwise write \(j=s-4k\). On \(0<v<1\) the ratio \(T'(v)/(4v^3)\) is a positive constant times \((j/v+1)^3(N-s-v)^3\), which decreases. Averaging with weight \(4v^3\) shows \(T(v)/v^4\) is nonincreasing. The same holds for \(E(v)/v^4\) since \(E/H=T/H+(1-T)(R/H)\) for \(H(v)=v^4\) and both summands are nonincreasing. Consequently \(E(1)\le I/I(v^4)<1\), whereas \(p(N)=0\). In particular both integrals in the comparison above are now available. In particular \(L(R)\le 5.5 I(R)\), using \(H(v)=v\).

In all cases \(p(s+1)>0.69q\). The table lists bounds \(Y+J\le h,\ L(E)\le P+cJ\), with \(J\ge0\).

| Position of \(s\) | \(J\) | \(h\) | \(P\) | \(c\) |
|---|---|---:|---:|---:|
| \(s<4k\), or \(s=4k,\ k\ge4\) | \(I\) | 0.015 | 0.139 | 5.5 |
| \(s>4k\) | \(I\) | 0.015 | 0 | 13 |
| \(s=4k,\ k=3\) | \(I-I(T)\) | 0.0074 | 0.194 | 6.7 |

We verify the table and the lower bound at \(s+1\) in three steps.

* Before the taper starts, \(T(1)=0\) and \(T(1+v)\le F(v)\) for \(0\le v\le1\), so \(L(T)\le5/36<0.139\).
* At \(s=4k\), the possibility \(k\le2\) is excluded by \(I\ge I(F(v/2))>0.015\). For \(k\ge3\), \(T(1)\le F(1/3)<0.174\). Here and before the taper, \(E(1)\le T(1)+R(1)<0.174+0.015/I(v)<0.31\). If \(k\ge4\), \(L(T)\le L(F(v/4))<0.139\). Thus the first row follows from \(L(E)\le L(T)+L(R)\) and \(I(R)\le I\). For \(k=3\), use \(I(T)>0.0076,\ L(T)<0.194\). Since \(J=I((1-T)R)\ge(1-0.174)I(R)\), we have \(L(R)\le 5.5J/(1-0.174)\le6.7J\), proving the last row.
* For \(s>4k\), integrality gives \(j\ge1\). Put \(H(v)=(1+v)^4-1\). Now \(T'(v)/H'(v)\) is a positive constant times \(((j+v)/(1+v))^3(N-s-v)^3\), nonincreasing on \([0,2]\). Hence \(T/H\) is nonincreasing by averaging with weight \(H'\). The same holds for \(R/H=(R/v)(v/H)\) and therefore for \(E/H\). The comparisons above give \(E(1)\le15I/I(H)<0.31\) and \(L(E)\le13I\).

**Bounding the next height by stationarity.** On cell \(s\), subtract the quadratic of curvature \(p(s+1)\) with roots \(t,1-e\) in local coordinates. The remainder is convex and vanishes at both roots, so \(Y\ge0.69(1-t)e/2\). Thus \(e<0.0631\). Stationarity yields
\[
 A_{s+1}=z_{s+2}-B_s>1/2-0.0017-0.31^2-2(0.0631)>0.275.
\]
We claim \(x_{s+2}<0.15q\). Otherwise \(s+2<N\) and \(z_{s+2}=0\). The chord bound gives
\[
 K(s+1+r)/q\ge0.15 r-r(1-r)/2.
\]
Thus the negative set in this cell lies in \([0,0.70]\) in local coordinates. For fixed length \(\ell\), moving this interval to the far right of \([0,0.70]\) minimizes the deficit of \(A\) and maximizes that of \(B\). Hence
\[
 \ell^2+0.60\ell\le1/2-A_{s+1}<0.225,\qquad
 B_{s+1}\ge1/2-1.40\ell+\ell^2.
\]
It follows that \(\ell<0.262\) and \(B_{s+1}>0.20\). The tail maximum from \(s+1\) gives \(x_{s+3}\ge-q/4\). Consequently
\[
 K(s+2+r)/q\ge0.15(1-r)-r/4-r(1-r)/2>0
 \quad(0\le r\le0.18),
\]
since this quadratic decreases there. Therefore \(B_{s+1}+A_{s+2}>0.20+2(0.18)-0.18^2-1/2>0\), contrary to stationarity at \(s+2\). This proves the claim. If \(s+2=N\), the claim already follows from \(x_N=0\) without using a further cell.

**Contradiction.** On cell \(s+1\) use \(G(r,v)\le r(1-v)\) and the joint bounds in the table to get
\[
 K(s+1+r)/q\le Y+0.15r-r(1-r)/2+rL(E)
 \le h+(P-0.35)r+r^2/2+h\max(cr-1,0).
\]
For the first two rows, the right side is negative at 0.10 and 0.24. For the last row it is negative at 0.07 and 0.205. Convexity gives strict negativity between each pair of test points \(l,r\), forcing
\[
 A_{s+1}\le1/2-2(r-l)+r^2-l^2<0.275
\]
in every case. This contradiction proves the strict bound. The same signal remains feasible after clipping, so nesting proves the width identity, including \(D=0\).

With no taper the first row applies directly whenever \(s+1<N\). Thus only \(i=N-2\) can be exceptional on an untapered finite record under the same convexity assumption. The half-line passage in TaperDepth.md then gives the non-strict \(3/2000\) bound at every fixed knot of a limiting witness.
