# Which part of the next coefficient is new?

Write \(T=t2^{-J}\), \(1\le t\le2\), \(v=W=G^{-1}(T)\), \(w=\sqrt v\), \(\lambda=2\pi/w\), \(s=J-2\). We use the functions, chains and orbit of Theorems 33--36 in the phase supplement. The error there is \(O(J^{-2})\) after the universal term of order \(J^{-1}\). We determine the coefficient hidden in that error. It contains a second, genuinely independent oscillation. Put
\[
 h=J+\Phi(t),\qquad A=\pi^2/3.
\]

**Theorem 38 (two more terms).** There is a continuous function \(\Xi\), with \(\Xi(2)=\Xi(1)\), such that uniformly in \(t\)
\[
 \lambda=h-\frac{A}{h}+\frac{4\pi^2\Xi(t)}{h^2}
                   +\frac{14\pi^4}{45h^3}+O(h^{-4}).                \tag{1}
\]
In powers of \(1/J\), the new coefficient at \(J^{-2}\) is
\[
                   K(t)= A\Phi(t)+4\pi^2\Xi(t).
\]
For \(\alpha=\log_2 t\), set \(L=\log_2(1/T)=J-\alpha\). Then \(h=L+u(t)\) with \(u(t)=\Phi(t)+\alpha\). The corresponding coefficient at \(L^{-2}\) is \(Au(t)+4\pi^2\Xi(t)\). As functions of \(\alpha\), the constant one and the periodic extensions of \(u,\Xi\) are linearly independent.

We first prove an expansion to arbitrary fixed order. Then we give an exact rational certificate for independence and a finite error estimate. No convergence of the formal expansion in its order is required or asserted.

# Removing the long central part of the orbit

Use analytic functions near zero defined by even and odd parts in \(w\),
\[
 C(v)+iw B(v)=\frac{iw}{\log(1+iw)},\qquad
 \begin{aligned}
 C(v)&=1+v/12-19v^2/720+O(v^3),\\
 B(v)&=1/2-v/24+3v^2/160+O(v^3).
 \end{aligned}
\]
The logarithm is the germ at one. The displayed coefficients follow by multiplication. The letter \(B\) now denotes the odd part divided by \(iw\). With \(F_v(x)=x+(x^2+v)/2\), put
\[
\begin{aligned}
 T_v(x)&=\frac2w\arctan\frac{w}{2+x},\qquad
 L_v(x)=\log\frac{(2+x)^2+v}{4},\\
 \mathcal E_v(x)&=C(v)T_v(x)+B(v)L_v(x)-1,\\
 H_v(x)&=\frac{2C(v)}w\arctan\frac{w}{x}-B(v)\log(x^2+v)\quad(x\ne0).
\end{aligned}
\]
Use continuous values at parameter zero. In particular \(H_0(x)=D(x)=2/x-\log|x|\). For the physical orbit through \(z=x_s\), summing the real angles and logarithms gives
\[
 \lambda C(v)=s+H_v(z)-H_v(-1)+\sum_{i<s}\mathcal E_v(x_i).
                                                               \tag{2}
\]
Indeed the total change of \(\arctan(x_i/w)\) is \(\pi-\arctan(w/z)-\arctan w\), even if a site is exactly zero. Along a single edge whose endpoints have the same nonzero sign,
\(H_v(x)-H_v(F_v(x))=1+\mathcal E_v(x)\).

**Theorem 39 (uniform expansion to fixed order).** For any fixed positive integer \(p\),
\[
 \lambda C(v)=J+\Phi(t)+\sum_{j=1}^{p-1}\Xi_j(t)v^j+O_p(v^p)
                                                            \tag{3}
\]
uniformly for \(1\le t\le2\) as \(J\to\infty\). Each coefficient is continuous, independent of the truncation order, and satisfies \(\Xi_j(2)=\Xi_j(1)\). In particular \(\Xi=\Xi_1\).

## Exact division before truncation

**Proof.** The essential point is that \(\mathcal E_v\) is divisible as an analytic germ by \(x^2+v\). At \(x=iw\), the logarithmic representation of the arctangent gives \(T_v(iw)=\log(1+iw)/(iw)\), and \(L_v(iw)=\log(1+iw)\). Hence \(\mathcal E_{-x^2}(x)=0\) by analytic continuation. Subtract this zero value and factor the difference in the second variable.

Assign weights one to \(x\) and two to \(v\). For \(\Delta=F_v(x)-x\), the difference quotient
\[
 \frac{(F_v(x))^{i+1}-x^{i+1}}{(i+1)\Delta}
\]
has leading term \(x^i\) with all other terms of higher weight. The numerator uses ordinary powers. Remove the terms of \(\mathcal E_v/\Delta\) successively through weight \(2p-1\), allowing monomial multiples in \(v\). This constructs a polynomial \(P_v(x)\) with \(P_v(0)=0\) such that
\[
 U_v(x)=\mathcal E_v(x)-P_v(F_v(x))+P_v(x)
\]
starts in weight at least \(2p+2\). Put \(Z_v=H_v+P_v\). In (2) one may now replace \(H,\mathcal E\) by \(Z,U\), respectively.

## A moving endpoint at fixed escape rate

For \(0\le\tau\le1/10\) denote by \(z(\tau,t)\) the unique point in \((4/5,23/10)\) with \(g_\tau(z)=t/4\). The proof of Theorem 34 supplies existence and uniqueness. It equals \(r\) at zero and the physical endpoint at \(v\). It is smooth in \(\tau\), with derivatives of every fixed order bounded uniformly and jointly continuous in \((\tau,t)\).

Indeed, in the \(y=1+x\) coordinate start at \(Y_k=2\exp(2^kt/4)\) and descend by \(Y_i=\sqrt{2Y_{i+1}-1-\tau}\). The true terminal value lies between \(Y_k-2\) and \(Y_k\). All reversed endpoints dominate their true values, at least \(9/5\). The initial error after reversal is at most \(2(5/9)^k\). Derivatives of these approximants obey
\[
 Y_i'=(Y_{i+1}'-1/2)/Y_i,\qquad
 Y_i''=(Y_{i+1}''-(Y_i')^2)/Y_i .
\]
The terminal derivatives vanish. Thus \(-5/8\le Y_i'\le0\), \(|Y_i''|\le125/256\). At higher orders the coefficient on the next derivative is still at most \(5/9\), with bounded lower-order terms from the product rule. Uniform convergence of all fixed derivatives follows inductively by difference quotients. For example take a common forward or backward step of length \(\eta\) inside the parameter interval. The error of each quotient is bounded by \(\eta/2\) times the uniform next derivative bound. First fix \(\eta\), use uniform Cauchy convergence of the functions, then let \(\eta\) decrease. This also proves the bounds for the derivatives at every fixed height above \(z\), by starting the reversal at arbitrarily high levels.

## Keeping the cut fixed while differentiating

Let \(m\) be the first physical nonnegative index, \(\ell=s-m\). Hold both integers fixed on the entire interpolation interval \(0\le\tau\le v\). Run \(a_i(\tau)\) forward from \(-1\) by \(F_\tau\) through \(m\), and \(b_i(\tau)\) backward from \(z(\tau,t)\) by \(x\mapsto\sqrt{1+2x-\tau}-1\) through \(\ell\). Their values at zero are the critical chains. Monotonicity sandwiches each starting site between its critical and physical values. In particular the forward sites \(i<m\) are negative and all backward sites are nonnegative, so no reverse radicand approaches zero.

Both lengths are comparable to \(J\). Indeed by Theorem 34 and the reciprocal estimates of Theorem 35,
\[
 \frac1{m+1}\le|a_m(0)|\le mv/2,\qquad
 \frac1{\ell+2}\le b_\ell(0)\le(9/8+\ell/2)v.
\]
Use \(v\le40/J^2\) and \(m+\ell=J-2\). For either family of starting sites \(X_i\) (indices \(0\le i<m\) or \(1\le i\le\ell\)),
\[
 |X_i|\le4/(i+1),\qquad
 |\partial_\tau^k X_i|\le c_k(i+1)^{2k-1}\quad(k\ge1).          \tag{4}
\]
For the positive size bound use \(1/b_0>1/4\). The first derivative costs at most \(1/2\) per edge in addition to the endpoint derivative. In the forward recursion the old derivative has multiplier \(1+a_i\in[0,1]\). In reverse it has multiplier \(1/(1+b_i)\le1\). At order \(k\ge2\) the extra products have derivative orders \(j,k-j\) with \(1\le j<k\), so each edge costs \(O_k((i+1)^{2k-2})\) by induction. Summation proves (4).

Consequently
\[
 |\partial_\tau^k [U_\tau(X_i(\tau))]|
        \le C_p(i+1)^{-2p-2+2k},\qquad 0\le k\le p.
\]
Indeed \(\tau=O((i+1)^{-2})\), so the convergent series near the origin gives a loss of one power for each partial \(x\)-derivative and two for each explicit parameter derivative. Each chain derivative of order \(j\) paired with an \(x\)-derivative thus costs \(2j\) powers by (4). Finitely many early indices use compact bounds. At \(\tau=0\) these estimates apply to every critical index by letting the physical lengths increase.

Taylor expansion at zero through degree \(p-1\) now costs \(O_p(v^p)\) in total, since the last derivative is summable. Extend the coefficients on both sides to infinite sums. For \(j<p\) this costs at most \(O_p(v^j J^{-2p-1+2j})=O_p(J^{-2p-1})\). The endpoint terms are smooth on fixed compact intervals away from zero. Thus the coefficients in (3) are obtained by adding the Taylor coefficients of
\[
 Z_\tau(z(\tau,t))-Z_\tau(-1)-2
\]
and those of the two residual families, starting at indices zero and one, respectively. The sums converge uniformly. At order zero the polynomial terms telescope away, giving \(\Phi\). Comparing truncations at fixed \(t\) gives uniqueness by successive division by \(v\). Comparing \((2,J)\) and \((1,J-1)\) gives the endpoint identities. This proves (3). \(\square\)

**Expansion in Theorem 38.** Take \(p=2\). Substitution gives
\[
 \lambda+\frac A\lambda-\frac{19\pi^4}{45\lambda^3}
 =h+\frac{4\pi^2\Xi(t)}{\lambda^2}+O(h^{-4}).
\]
Matching powers gives (1), since \(19\pi^4/45-A^2=14\pi^4/45\). The derivative of the explicit left side minus the displayed inverse-square term is \(1+O(h^{-2})\) near \(h\), so the residual controls the root error uniformly. The same argument converts (3) to any fixed order.

# Evaluating the derivative without a physical orbit

Write \(a_i,b_i\) for the critical values, with dots for parameter derivatives at zero, keeping \(t\) fixed. Use the recurrence for \(p_i\) of Theorem 35. For \(m\ge4\) put \(P=\sum_{i=1}^m p_i x^i\) and determine \(Q=\sum_{i=1}^{m-2}q_i x^i\) by requiring
\[
 E_1^*(x)-P'(F_0(x))/2-Q(F_0(x))+Q(x)=O(x^m),                 \tag{5}
\]
where
\[
 E_1^*(x)=-\frac2{3(2+x)^3}+\frac1{6(2+x)}
              +\frac1{2(2+x)^2}-\frac{L_0(x)}{24}.
\]
This is \(\partial_v\mathcal E_v|_0\). In (5) degrees zero and one cancel automatically. At degree \(n=2,\ldots,m-1\) subtract the already known coefficients of \(Q(F_0)-Q\) from the forcing and multiply by \(2/(n-1)\) to obtain \(q_{n-1}\). For example \(q_1=-5/96,\ q_2=109/5760\). These are precisely the first two parameter layers of the weighted subtraction, through weight \(m\) in the polynomial. One can stop after quotient weight \(m-1\) in the proof above, since \(m\ge4\) suffices for \(p=2\).

**Theorem 40 (first derivative certificate).** Put \(N=32m,\ d=1/m,\ y=d+d^2/2\), and write \(\|P\|_y=\sum |p_i|y^i\), with the same convention for other polynomials. Set
\[
\begin{split}
 L_m&=2+\tfrac12\|P'\|_y+\|Q\|_d+\|Q\|_y,\\
 I(x,h)&=-\frac2{3x^3}-\frac1{2x^2}+\frac1{6x}
           +\frac{\log|x|}{12}+Q(x)+(D'(x)+P'(x))h .
\end{split}
\]
Then
\[
 \left|\Xi(t)-I(b_N,\dot b_N)+I(a_N,\dot a_N)\right|
 \le\frac{12m^2}{N}\,8^{2-m}\big[L_m+12m^2(m+2)\big].          \tag{6}
\]

**Proof.** Telescope the identity for \(Z_v\) on each finite critical chain, differentiating at zero. Each finite edge stays strictly on one side of zero for sufficiently small parameter. The endpoint derivative terms cancel the outer ends. The forward edges have indices \(0,\ldots,N-1\), the reverse edges \(1,\ldots,N\), leaving \(I(b_N,\dot b_N)-I(a_N,\dot a_N)\). The integer offsets have zero derivative. The chain derivatives obey
\[
 \dot a_0=0,\quad \dot a_{i+1}=(1+a_i)\dot a_i+1/2,\qquad
 \dot b_{i+1}=(\dot b_i-1/2)/(1+b_{i+1}).
\]
In particular \(\dot b_0\) includes the motion of the escape endpoint.

The norm at \(d\) of \(U_0\) is at most four by Theorem 35, with no terms below degree \(m+2\). For \(m|x|\le1/8\) differentiation therefore gives
\[
 |U_0'(x)|\le4m(m+2)(m|x|)^{m+1},
\]
since the degree factor times the remaining geometric power decreases. The derivative in the parameter at fixed \(x\) in (5) is bounded by \(L_m(m|x|)^m\) there. Indeed the norm of \(E_1^*\) at \(d\le1/4\) is below two by its geometric and logarithmic series. Now \(|x\dot x|\le3\) on both tails, so the entire differentiated residual is bounded by \([L_m+12m^2(m+2)](m|x|)^m\). Use \(m|x|\le1/8\) and sum the remaining squares, at most \(2(|a_N|+b_N)\le12/N\). This proves (6). \(\square\)

## Reproducible separation

Use exact rational arithmetic as in jet.py. For (6) take \(m=28\), precision \(P_*=192\), \(k=\lceil\log_2 P_*\rceil\), \(a=2^kt\), \(\epsilon=2^{-P_*}\). Enclose the terminal ordinate by
\[
 [2\,\mathrm{Exp}_{P_*}(a)/(1+8\epsilon)-2,\quad 2\,\mathrm{Exp}_{P_*}(a)]
\]
using Theorem 30, and its derivative by \([-1,0]\) by the moving endpoint proof. Reverse \(k+2+N\) times by the square root and derivative formulas. In each step the derivative is nonpositive, hence its lower bound divides the lower numerator by the smaller new ordinate. Compute the negative chain and derivative forward. Round each coordinate outwards at grid spacing \(\epsilon\). The new forward derivative is increasing in both inputs on this domain. Integer square roots give the directed square root bounds. The rectangles are checked to have \(1/(2N)\le|x|\le5/N,\ |h|\le N\).

Evaluate the rational part of \(I\) at a corner and add the two side lengths times absolute bounds on the corresponding partial derivatives. For these bounds replace every inverse power of \(|x|\) by the corresponding power of \(2N\), every positive power by that of \(5/N\), and \(|h|\) by \(N\). Bound \(\log(b_N/|a_N|)/12\) separately by monotonicity and the floored series of Theorem 35. Apply (6) and round outwards. The result gives
\[
\begin{split}
 -0.12660114095095730&<\Xi(1)<-0.12660114095095725,\\
 4.32803705\cdot10^{-8}&<\Xi(3/2)-\Xi(1)<4.32803706\cdot10^{-8}.
\end{split}
\]
Let \(U(t)=u(t)-u(1), V(t)=\Xi(t)-\Xi(1)\). With the profile of Theorem 35 at 90 bits and the logarithm series at 128 bits, the exact interval comparisons in jet.py give
\[
 1.2212961\cdot10^{-16}
 < U(5/4)V(3/2)-U(3/2)V(5/4)
 <1.2212962\cdot10^{-16}.
\]
These strict comparisons use rational endpoints before any printing in decimal. The determinant proves independence and completes Theorem 38. \(\square\)

# A finite error bound and a fifth-order inverse window

**Theorem 41 (finite remainder).** Put \(C_2(v)=1+v/12-19v^2/720\). For \(J\ge20\), \(1\le t\le2\),
\[
       |\lambda C_2(v)-J-\Phi(t)-v\Xi(t)|\le11000 v^2.          \tag{7}
\]
The constant is deliberately conservative.

**Proof.** In (2) use \(C_2\) and \(B_2=1/2-v/24+3v^2/160\) throughout, and \(P_v=P+vQ\) at \(m=4\) in (5). The angle identity holds for these polynomials exactly. The residual still starts at weight six and the two coefficients under study are unchanged.

## Derivative bounds with their domains

On \(-1\le x\le3/2\), write \(U^{[1]}=\partial_v U_v|_0\). The following estimates separate the zero-parameter derivatives from the one needed on the whole interval.
\[
\begin{aligned}
 |U_0'(x)|&\le4|x|^5,& |U_0''(x)|&\le171|x|^4,&
 |(U^{[1]})'(x)|&\le39|x|^3,\\
 |\partial_x\partial_\tau^2 U_\tau(x)|&\le293(|x|+\tau)
 &&(0\le\tau\le1/10).
\end{aligned}
\]
Here are finite rational details to reproduce the bounds. Put \(R=(2+x)^2+\tau\),
\[
 S=2B_2(\tau)(2+x)-2C_2(\tau)+R\,\partial_x[P_\tau(x)-P_\tau(F_\tau(x))].
\]
Then \(\partial_x U_\tau=S/R\). Form \(S_x^*=S_xR-SR_x,\ S_v^*=S_\tau R-S,\ S_{vv}^*=(S_v^*)_\tau R-2S_v^*\). The denominator powers are \(1,2,2,3\), respectively, including the original numerator. For the negative and positive intervals use \((r,D)=(1,1),(3/2,4)\) with \(|x|\le r,\ R\ge D\). The table gives strict upper bounds on the following sums, also checked by weights in jet.py.

|Numerator|Weight|Negative side|Positive side|
|---|---|---|---|
|\(S\)|5|4|2|
|\(S_x^*\)|4|171|24|
|\(S_v^*\)|3|39|7|
|\(S_{vv}^*\)|1|293|19|

For rows one through three set \(\tau=0\). Sum \(|c_{i0}|r^{i-k}/D^e\) for the indicated weight \(k\) and denominator power \(e\), using coefficients \(c_{ij}\) of \(x^i\tau^j\). For the last row sum \(|c_{ij}|r^{i-1}10^{-j}/D^3\) for \(i\ge1\) and \(|c_{0j}|10^{1-j}/D^3\) for \(i=0,\ j\ge1\). Lower weights vanish.

At \(x=0\) the residual starts at degree three in \(\tau\) and its absolute coefficient sum at radius one is below four. Indeed the norms for \(T_\tau(0)\) and \(L_\tau(0)\) are bounded by \(4/3\) and \(1/3\), respectively, and the polynomial difference there costs less than \(1/4\). Hence \(|\partial_\tau^2 U_\tau(0)|\le24\tau\), since \(j(j-1)10^{3-j}\le6\) for \(j\ge3\). Integrating the fourth row gives
\[
 |\partial_\tau^2 U_\tau(x)|\le24\tau+293(x^2/2+\tau|x|)
 \le 300(x^2+\tau).
\]

## Summation including the moving cut

Write \(u_i=|X_i(0)|,\ c_i=5/8+i/2\) for either family in (4). Then \(u_i c_i\le3,\ |X_i'|\le c_i,\ |X_i''|\le(i+1)c_i^2\) by the recursion. On the reverse side the starting sites have \(i\ge1\), so the second derivative is bounded by \(125/256+i c_i^2\le(i+1)c_i^2\). The moving endpoint at index zero is handled separately. Thus \(u_i^3|X_i''|\le108\), using \((i+1)/c_i\le2\). The actual starting sites have \(|X_i(\tau)|\le u_i\) and are in \([-1,3/2]\), since \(b_1<1.4\).

Expand first in the parameter at fixed \(X_i(v)\), then expand \(U_0(X_i(v))\) to first order and \(U^{[1]}(X_i(v))\) to order zero. The error relative to the constant and linear coefficients at the critical site is at most
\[
 v^2\left[150(u_i^2+v)+
  \tfrac12(171\cdot9+4\cdot108)u_i^2+39\cdot3u_i^2\right].
\]
The sum is below \(9100v^2\), since \(\sum u_i^2\le2(1+r)<7\) and \(sv\le2\).

For the omitted critical tails \(u_i^2\le5v\) by the cut estimates of Theorem 34. Integration gives \(|U_0|\le u_i^6\) and the full first derivative costs at most \((39/4+12)u_i^4\). Including the factor \(v\) on the latter, the tails cost at most \(135v^2\sum_{\rm tails}u_i^2<650v^2\), using \(2(|a_m|+b_\ell)<4.8\) with \(m\) now the cut index.

Finally each endpoint costs at most \(500v^2\). For clarity, for \(4/5\le|x|\le23/10\) use
\[
 H_\tau(x)=2C_2(\tau)\int_0^1\frac{x\,du}{x^2+\tau u^2}
                    -B_2(\tau)\log(x^2+\tau).
\]
The integral and its first and second parameter derivatives are bounded by \(5/4,(5/4)^3/3,2(5/4)^5/5\). The logarithm and its first and second parameter derivatives are bounded in magnitude by \(2,(5/4)^2,(5/4)^4\). For spatial derivatives use \(\partial_x H_\tau=-2(C_2+x B_2)/(x^2+\tau)\). Direct substitution of \(P_\tau\) and the two quadratics bounds each first or second partial derivative of \(Z_\tau\) by 100. Since \(|z'|,|z''|<1\), the claimed endpoint allowance follows by the chain rule. Adding the three allowances proves (7). \(\square\)

**Theorem 42 (one extra interval update).** For \(J\ge20\) the routine jetwindow in jet.py gives a rigorous interval for \(W\) of relative width \(O(J^{-5})\), uniformly in normalized rational \(t\). The cost is polynomial in the bit lengths of \(J\) and \(t\).

**Proof.** Put \(n=\operatorname{bits}(J)\), \(d=6n+16\). Use the interval for \(\lambda\) in Theorem 37 with both \(\pi\) and the profile evaluated at precision \(d\), intersected with \([J,J+3]\). This initial interval has width \(O(J^{-2})\), so \(v=(2\pi/\lambda)^2\) has width \(O(J^{-5})\) by interval evaluation. With \(m=n+16,\ P_*=4m+96\), (6) and the rounding procedure above give \(\Xi\) with width \(O(J^{-2})\), as verified below. Evaluate once by ordinary interval operations
\[
 J+\Phi+v(\Xi-\lambda/12)+19\lambda v^2/720
                  +[-11000,11000]v^2 .
\]
The width is \(O(J^{-4})\). Intersect with the original phase interval, then invert using the outward bounds on \(\pi\). Inclusion follows from (7) and the relative width follows from \(\lambda\ge J\). This update uses the existing enclosure for \(\lambda\) on the right, so there is no implicit equation to solve.

## Precision and size details

At radius \(y\) from Theorem 40, \(\|P'\|_y\le2m^2\) by \(i!\le m^{i-1}\). Thus the forcing in (5) has norm at \(1/m\) at most \(2+m^2\). In the recurrence for \(|q_{n'-1}|/m^{n'-1}\) the contribution from \(i=n'-j,\ j\ge2\), is at most \(2/(j!2^j)\) times \(|q_i|/m^i\), since \(\binom ij m^{1-j}\le(n'-1)/j!\). The sum of these multipliers is below \(1/3\). Induction bounds every scaled coefficient by \(3m(2+m^2)\), hence \(L_m\) is polynomial in \(m\). The error in (6) is \(O(\operatorname{poly}(n)2^{-3n})\).

Here are details that ensure the outward rounding stays on the indicated branches for all these choices. Write \(H=2^{P_*}\), \(\epsilon=1/H,\ N=32m\), so \(m\ge21\). The forward height width is at most \(2N\epsilon\) by nonexpansion, since the exact magnitudes are at least \(1/(N+2)\). Inductively this keeps the grid within the negative interval. In reverse the initial log width is below \(40\epsilon\) by \(a\ge P_*\). Each step is nonexpansive in log coordinates above one and the two roundings add at most \(4\epsilon\). Indeed the true ordinates throughout exceed \(1+1/(N+2)\), and the resulting bound \(10N\epsilon\) is less than \(1/(10N)\), so the lower ordinate remains above one by induction. The final reverse height width is at most \(40N\epsilon\).

Derivative widths contract as well, except for the uncertainty carried from the heights. At a reverse step with new lower ordinate \(Y\), the old width is divided by at least \(Y\). The extra width is at most \(40N^2\epsilon+2\epsilon\), by the log width and the derivative bound \(N\) on the computed chain. This latter bound follows directly from starting at magnitude at most one, division by ordinates above one and at most \(1/2+\epsilon\) growth per step, with \(N+k+2<3N/2\). For the initial derivative uncertainty the first two divisors alone have product at least \(e^{3a/4}\), by the escape enclosure \(2e^{a/2^j}-2\) at \(j=1,2\) and the log width. Its remaining contribution is below \(\epsilon\). In the forward direction the multiplier is at most one and each step adds at most \(2N^2\epsilon+2\epsilon\) to the width. These estimates justify the endpoint rectangle tests and bound all propagated errors by a polynomial in \(m\) times \(\epsilon\), including evaluation of the rational part and the log series. This proves the asserted precision.

The rational recurrences also have polynomial bit size. For instance if \(D_i=4^i i!(i+1)!\), one may use \(24D_mD_i\) as a denominator for \(q_i\). In the forcing at degree \(j=i+1\) the geometric terms have denominators dividing \(12j2^j\) and the differentiated polynomial uses shifts of at most \(j+1\) bits after scaling by \(D_m\). Multiplication by \(2/i\) is covered by \(D_i\) and the factor 24. The earlier \(q\) terms obey the same shift divisibility as in Theorem 35. The coefficient bounds control the numerators. All grid coordinates have \(O(m)\) bits since the top exponent is \(O(P_*)\). Exact Horner operations, binomials, logarithm sums and interval operations therefore require only polynomial work, including the rational input. \(\square\)

\clearpage
## What the calculation certifies

Run jet.py with assertions enabled and Python 3.10 or later alongside inverse.py and phasefast.py. No third-party arithmetic library is needed. The script also compares two truncation orders, checks 93 original coefficient tables and tests the fallback counters. In 36 comparisons with direct inversion through \(J=2048\), the absolute left side of (7) divided by \(v^2\) was below one. This is a sample observation. The proven constant in (7) is 11000. The following widths for \(t=1\) are rounded upwards.

|Exponent \(J\)|Relative width below|
|---|---|
|\(10^4\)|\(6.86\cdot10^{-13}\)|
|\(10^6\)|\(6.87\cdot10^{-23}\)|
|\(10^{10}\)|\(6.87\cdot10^{-43}\)|
|\(10^{20}\)|\(6.87\cdot10^{-93}\)|

The fifth-order window is an optional calculation. The default solver keeps the less expensive cubic window. The new analysis is a written proof with exact computational checks. Lean verifies the real tail formula of Theorem 35 and a separate integer inversion branch. It does not yet verify Theorems 38--42.
