# Linear attainment and the domain of an order constraint

This note concerns the integer grid, the full past, and a normalized finite exponential bank \(p=\rho\) as in the article. Let \(A\ge0\), \(D=2A\), and \(L\ge0\). Write \(V(d)\) for the shifted unrestricted optimum at width \(d\), so unrestricted risk at noise radius \(A\) is \(A+V(D)\). All assertions concern exact real arithmetic.

The Lean results in OrderRule and Tradeoff give the minimax values for general rules. The proof below establishes additional results about linear attainment. These additional arguments are mathematical proofs outside Lean.

## Statement

For a rule \(R\), consider the condition
\[
 R(y)-R(z)\le Lt
 \qquad(t\ge0,\ y_j\le z_j\le y_j+t\text{ for all }j).
 \tag{1}
\]
On the whole sequence space, this compares ordered pairs whose difference is bounded. It imposes no test on an unbounded difference. Global order preservation instead requires \(R(y)\le R(z)\) for every \(y\le z\), with no restriction on their difference.

The minimax error among arbitrary rules under (1) is
\[
 \mathcal E(A,L)=
 A+\sup_{d\ge D}\{V(d)-(d-D)L\}.
 \tag{2}
\]
The supremum in (2) is attained. The same error is attained by an affine-exact linear filter on the natural data space
\[
 X=\{y\in\mathbb R^{\mathbb N_0}:\sup_j |y_j|/(1+j^2)<\infty\}.
\]
Its coefficients have exponential decay and total negative mass at most \(L\). Every admissible noisy observation belongs to \(X\), by Taylor's inequality. No fixed recurrence degree or free prefix length is imposed here.

For \(L=0\) the optimal filter on \(X\) is order preserving even for unbounded differences in \(X\). For arbitrary globally order-preserving rules on **all** sequences the minimax error is again
\[
 \mathcal E(A,0)=A+V(1/16).
\]
This latter minimum is attained by the nonlinear envelope of OrderRule. A globally order-preserving algebraic linear map on all sequences can approach it arbitrarily closely, but cannot attain it. The final section proves this distinction.

## The lower bound on observation rules

For \(d\ge D\), take any admissible witness \(g\) with sample values in \([-d,0]\) and \(\operatorname{Lip}(g')\le1\). Use the two opposite inputs \(\pm(A+g)\). Set \(y_j=\min(g(j)+D,0)\). Then
\[
 D-d\le y_j\le0,\qquad |y_j-(g(j)+A)|\le A.
\]
The respective observations \(y,-y\) are therefore possible, and \(y\le-y\le y+2(d-D)\) coordinatewise. A guarantee of error \(W\) implies
\[
 2(A+I(g)-W)\le R(y)-R(-y)\le2(d-D)L.
\]
Taking the supremum over \(g\) and then \(d\) proves the lower bound in (2). The proof uses only possible observation pairs, so it works on \(X\) and also under a condition imposed only on possible pairs.

For a tap rule \(R_\beta(y)=\sum_j\beta_j y_j\) with \(\sum_j(1+j^2)|\beta_j|<\infty\), condition (1) on \(X\) is equivalent to
\[
 P(\beta):=\sum_j(-\beta_j)_+\le L.
\]
The sufficiency follows term by term. Necessity follows by setting \(y=0\) and \(z_j=\mathbf 1_{\{\beta_j<0\}}\). This necessity argument uses all of \(X\). The lower bound above needs only sufficiency.

## An envelope on the whole sequence space

Here is the matching upper bound used in Lean. Put \(M=\mathcal E(A,L)\) as given by (2). It is finite by clipping. Choose an integer \(K>0\) at least \(\mu=I(t)\) and put \(B=K^2+I(t^2)\). For a history \(y\) take the supremum of
\[
 \min(y_0,y_K)-A-B+M,\qquad I(f)-M-L\delta
\]
where the first number is always included. In the second expression range over signals and \(\delta\ge0\) with
\(y_j-A-\delta\le f(j)\le y_j+A\).
Taylor's inequality at zero, integrated and also applied at \(K\), gives
\[
 \left| I(f)-(1-\mu/K)f(0)-(\mu/K)f(K)\right|\le B .
\]
The coefficients are nonnegative and sum to one. This bounds the supremum above, even on inconsistent histories. Under the comparison in (1), the first number can only increase, and replacing \(\delta\) by \(\delta+t\) preserves every signal candidate at \(z\). Thus (1) holds.

If \(g\) produces \(y\), its own candidate gives the lower guarantee with \(\delta=0\), and the first number is at most \(I(g)+M\). For every other candidate \((f-g)/2-A\) is admissible at \(d=D+\delta/2\), so
\(I(f)-I(g)\le 2(A+V(d))\le2M+L\delta\).
This proves the upper guarantee.

At \(L=0\) one may drop the lower constraint on \(f\) entirely. The same proof works since every signal with nonpositive samples has integral at most \(V(1/16)\). Indeed, on each finite record choose a width containing its finitely many samples, use finite clipping and pass to the limit by integrability and exhaustion. The resulting rule preserves order even across unbounded differences.

## A convex optimization over heights

Use the cell kernel and hat notation of the article. For \(x\in\ell^1(\mathbb N_0)\) with \(x_0=0\), set \(x_{-1}=0\),
\[
 M_j=\int_0^\infty(1-|t-j|)_+p(t)\,dt,\qquad
 \beta_j(x)=M_j+2x_j-x_{j-1}-x_{j+1}.
\]
Let \(C_j(x)\) be the integral of \(|K|\) over cell \(j\), where \(K''=p\) there with endpoint values \(x_j,x_{j+1}\). Put
\[
 P(x)=P(\beta(x)),\quad J_d(x)=\sum_{j\ge0} C_j(x)+dP(x),
 \qquad Z_m=\sum_{j\ge m} C_j(0).
\]
All sums are finite. The hats sum to one in total mass and \(C_j(0)\le p(j)/8\) by the zero-endpoint Green bound. The finite bank has \(p(j)\le C e^{-c j}\) for some \(C,c>0\), so \(Z_m\) decays exponentially. On a cell the difference between kernels is the linear interpolant of the height differences, giving
\[
 |x_j|/4-C_j(0)\le C_j(x)\le |x_j|+|x_{j+1}|+C_j(0).
 \tag{3}
\]
For the lower bound one may use
\(\int_0^1 |(1-t)u+tv|\,dt\ge (|u|+|v|)/4\), also valid at opposite signs by integrating the two triangles.

RecordLimit.identify gives exactly
\[
 V(d)=\inf_{x\in\ell^1,\ x_0=0} J_d(x)
 \quad(d\ge0).
 \tag{4}
\]
The full-height objective in (4) is used here even before checking second moments of a minimizer.

For \(l\ge0\) define \(G(l)=\inf_{P(x)\le l}J_D(x)\) on this same height space. Both this infimum and that in (4) are attained. Indeed the zero-height trial has nonnegative taps, so costs in a minimizing sequence can be bounded by \(Z_0+1\). From (3) its \(\ell^1\) norms are bounded by \(4(2Z_0+1)\). Extract successively at each coordinate and take a diagonal subsequence. Fatou for the counting measure gives a summable limit with height zero at the origin. The cost of each cell and each individual tap loss depends continuously on finitely many coordinates. Fatou therefore preserves \(P(x)\le l\) when imposed, and gives lower semicontinuity of \(J_D\) or \(J_d\). This proves attainment.

## Selecting the price of negative mass

The function \(G\) is finite, nonincreasing and convex on \([0,\infty)\). For convexity, mix two feasible height arrays in the same proportions as their budgets and use convexity of \(P\) and \(J_D\).

If \(L>0\), take a supporting slope \(-\eta\) at \(L\), with \(\eta\ge0\). Such a finite slope exists because the left secant slopes are bounded above by every right secant slope. All these slopes are nonpositive, and the two sets are nonempty. Thus for every height array
\[
 J_D(x)\ge G(P(x))\ge G(L)-\eta(P(x)-L).
\]
Set \(d=D+\eta\). Then \(J_d(x)\ge G(L)+\eta L\). A constrained minimizer \(x_*\) gives the reverse inequality, since \(J_D(x_*)=G(L)\) and \(P(x_*)\le L\). Consequently
\[
 J_d(x_*)=V(d)=G(L)+(d-D)L,\qquad
 (d-D)(L-P(x_*))=0 .
 \tag{5}
\]
For every \(w\ge D\), using \(x_*\) as a trial gives \(V(w)-(w-D)L\le G(L)\). This proves the supremum identity and its attainment in (2) at the level of heights.

For \(L=0\), choose any \(d>\max(D,1/16)\) and take a minimizer \(x_*\) at \(d\). The half-line clipping equality gives \(V(d)=V(1/16)\). But
\[
 V(1/16)\le J_{1/16}(x_*)=V(d)-(d-1/16)P(x_*),
\]
so \(P(x_*)=0\). Then \(J_D(x_*)=V(d)\), and every feasible array for \(G(0)\) has \(J_D=J_d\ge V(d)\). This proves (5) at \(L=0\) as well. One can use the clipping equality to restrict the supremum in (2) to the compact interval \([D,\max(D,1/16)]\).

## A tail estimate for every penalized minimizer

For a minimizer \(x\) at a fixed finite \(d\ge0\), set \(S_m=\sum_{j\ge m}|x_j|\). Keep its heights through \(m\) and set all later heights to zero. The earlier cells and taps with indices below \(m\) are unchanged. At \(m\) the tap changes by \(x_{m+1}\), so the increase of its negative part is at most \(|x_{m+1}|\). The new tap at \(m+1\) is \(M_{m+1}-x_m\), with negative part at most \(|x_m|\). The later taps are nonnegative. The new cell costs starting at \(m\) sum to at most \(Z_m+|x_m|\). Minimality, after cancellation at the interface and discarding the original nonnegative losses beyond \(m\), gives
\[
 \sum_{j\ge m}C_j(x)
 \le Z_m+(1+d)|x_m|+d|x_{m+1}|.
\]
Together with (3) this implies
\[
 S_m\le 8Z_m+4(1+d)(S_m-S_{m+2}),\qquad
 S_{m+2}\le\left(1-\frac1{4(1+d)}\right)S_m+\frac{2Z_m}{1+d}.
 \tag{6}
\]
Choose \(0<r<1\) with \(r>e^{-c}\) and \(r^2>1-1/[4(1+d)]\). If \(Z_m\le C_0 e^{-cm}\), take \(B_0\) at least \(S_0,S_1/r\) and \(2 C_0/((1+d)(r^2-1)+1/4)\). Induction in (6) gives \(S_m\le B_0 r^m\). In particular both \(x\) and its taps have exponential decay. These decay constants may depend on the bank and the selected width.

## From the minimizer to a physical rule

The hat interpolants reproduce \(1,t\). Consequently \(\sum_j M_j=1\) and \(\sum_j jM_j=\int_0^\infty t p(t)\,dt\). Summing the second differences telescopically gives the same identities for \(\beta(x_*)\), using \(x_{-1}=x_0=0\) and exponential decay. Thus \(\beta(x_*)\) reproduces every affine signal and is absolutely summable with the weight \(1+j^2\).

Twice integrating by parts on each cell gives
\[
 I(f)-\sum_j\beta_j(x_*)f(j)=\int_0^\infty K(t) f''(t)\,dt .
\]
Indeed the derivative jumps give the displayed taps. At a terminal integer \(n\) the residual terms involve \(x_n f'(n)\) and \(K'(n-) f(n)\). Here \(K'(n-)=x_n-x_{n-1}+\int_0^1 t\,p(n-1+t)\,dt\), also exponentially small. Every allowed signal grows at most quadratically and its derivative at most linearly, so these terms vanish. Integration by parts is legitimate for the absolutely continuous derivative on every compact interval.

Taking the supremum of the curvature term gives \(\int |K|\), attained by integrating \(\operatorname{sgn} K\) twice. Choosing the noise independently with \(e_j=-A\operatorname{sgn}\beta_j\) adds \(A\sum_j|\beta_j|=A+DP(x_*)\) in the same direction. Thus the exact risk is \(A+J_D(x_*)=A+G(L)\). Equations (2) and (5) and the preceding lower bound prove optimality even against nonlinear rules. These conclusions use no assumption about affine exactness of competing nonlinear estimators.

## Why the domain matters

On \(X\), the constructed rule is linear with absolutely convergent sums. Its coefficient formula is only guaranteed to converge on its natural domain. A linear extension to the vector space of all real sequences exists by extending a vector-space basis of \(X\) and assigning arbitrary images to the extra basis vectors. Any such extension preserves (1), because \(z-y\) in that test is bounded and belongs to \(X\). This is an algebraic existence statement with no algorithmic interpretation. For general rules on all sequences, Tradeoff.minimax gives an explicit envelope instead.

A globally order-preserving linear functional on all sequences is necessarily a finite nonnegative combination of coordinates. Otherwise, for every \(n\) there would be a nonnegative sequence supported on indices at least \(n\) with strictly positive image. Indeed if all such images vanish, decomposition into positive and negative parts kills the entire tail subspace. Scale these sequences to have image one. Their pointwise sum is finite at each coordinate but dominates every partial sum, which would force its image to exceed every integer.

No finite-support affine-exact filter with \(P(\beta)\le L\) attains (2). A rule of finite risk is automatically affine-exact by testing arbitrary multiples of affine signals. Let \(N\) bound its support. Since the first moment of \(p\) is positive, choose \(l>0\) with \(\beta_l>0\). For an integer \(r>N\) perturb the taps by
\[
 \Delta\beta_0=(r/l-1)\tau,\qquad
 \Delta\beta_l=-(r/l)\tau,\qquad
 \Delta\beta_r=\tau .
\]
For sufficiently small \(\tau>0\) both moments are preserved and negative mass cannot increase. The Peano kernel
\[
 K_\beta(t)=\int_t^\infty (u-t)p(u)\,du-\sum_{j>t}(j-t)\beta_j
\]
decreases by \(\tau T(t)\), where \(T(t)=(r-t)_+-(r/l)(l-t)_+\) is nonnegative and at most \(r\). This formula and the risk formula follow directly from Taylor's integral remainder and the two moment identities. On \([N,r]\) the old kernel is strictly positive, so after fixing \(r\) one can take \(\tau\) small enough to retain positivity there. The integral of its absolute value decreases on that interval by \(\tau(r-N)^2/2\), while the possible increase before \(N\) is at most \(\tau Nr\). Nothing changes after \(r\). Take \(r\) large enough that \((r-N)^2/2>Nr\), then choose \(\tau\). The total risk strictly decreases.

Finite-support rules with the same negative-mass constraint nevertheless approach (2). Truncate the optimal taps after \(N\). For each of the positive and negative tails separately, replace its unsigned mass by a distribution of the same mass on the two integers bracketing its conditional mean, with weights preserving that mean. Skip a zero tail, and use one integer if the mean is integral. These replacements are supported beyond \(N\). They preserve both moments and cannot increase total negative mass. Their second moments are at most those of the original tails, since the piecewise linear interpolant of \(j^2\) on the integers is convex and Jensen's inequality applies. Hence the weighted absolute tap difference tends to zero. Taylor's bound after cancelling affine terms gives a risk difference at most
\[
 \sum_j (j^2/2+A)|\Delta\beta_j|,
\]
which tends to zero. At \(L=0\) these are globally order-preserving linear rules on the whole sequence space. Thus the infimum over that smaller class agrees with the nonlinear minimum, even though no member of that class attains it.
