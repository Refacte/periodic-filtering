# Certifying lags from finite contact residuals

A finite list of proposed heights and depths suffices for an independent check. The proposals can come from any numerical method. No lower bound on the optimal value is needed. In a slowly varying tail an additional geometric estimate can remove the dependence of the truncation length on the slowest decay time. We state the conditions for this improvement explicitly.

## A finite energy budget

Use the half-line plateau problem at width \(1/16\), before testing any requested width \(D\ge0\). Positive rescaling of the density is harmless. Denote the exact heights and depths by \(x_j,d_j\), put \(m_j=\int_0^1 v p(j+v)\,dv\), and take \(U=.000685\), so \(0\le d_j\le U\). For height data \(y\), let \(K_y\) on each unit cell be the function with second derivative \(p\) and those endpoints. Write \(A_j(y),B_j(y)\) for its sign integrals with weights \(1-v,v\) on cell \(j\). Put
\[
 \Delta u_j=u_{j-1}-2u_j+u_{j+1},\qquad
 M_j=\int_0^\infty(1-|t-j|)_+p(t)\,dt,\qquad
 \beta_j(y)=M_j-\Delta y_j\quad(j\ge1).
\]
The exact taps satisfy \(\beta_j(x)\ge0,\ d_j\beta_j(x)=0\). Write \(F_j(y)=B_{j-1}(y)+A_j(y)\). The exact balances and the isolation of depressed samples give
\[
 F_j(x)=-\Delta d_j,\qquad
 \boxed{\,d_j=\tfrac12(F_j(x))_+\,}\qquad(j\ge1).
\]
In particular recovering the depths requires only the two incident sign integrals. There is no need to integrate a succession of errors in the second differences.

Take integers \(1\le h<n\) with \(d_h=\cdots=d_n=0\), for example beyond the last possible depression identified by the moment test. Propose heights \(y_0,\ldots,y_n\) and depths \(u_0,\ldots,u_n\) with \(y_0=u_0=0,\ 0\le u_j\le U,\ u_h=\cdots=u_n=0\). For \(1\le j\le n\) use
\[
 v_j=y_j-x_j,\qquad
 W_j=\max\{|y_j+m_{j-1}|,\ |y_j-2m_j|\}.
\]
Then \(|v_j|\le W_j\). Indeed, the local height bound from the selected-lags supplement gives \(x_j\le2m_j\). If \(x_j<0\), both neighboring heights are positive by the sign changes on the incident cells. Nonnegativity of the tap yields \(-2x_j\le M_j\le2m_{j-1}\).

For \(1\le j<n\) form the residual \(r_j=F_j(y)+\Delta u_j\). Define
\[
 R=\sum_{j=1}^{n-1}\left(W_j|r_j|+u_j(\beta_j(y))_+
              +(U-u_j)(-\beta_j(y))_+\right).
\]
This is nonnegative, including when the trial has negative taps. Denote differences of sign moments at \(y,x\) by \(\delta A_j,\delta B_j\). Define
\[
 \eta_j=\int_j^{j+1}(K_y-K_x)
       (\operatorname{sgn}K_y-\operatorname{sgn}K_x),\qquad
 E_m=\sum_{j=0}^{m-1}\eta_j.
\]
Each \(\eta_j\) equals twice the integral of \(|K_y|+|K_x|\) over the sign disagreement set on that cell. The finite certificate is
\[
 \boxed{\,E_h\le R+W_n.\,}
\]
In particular the price of truncation involves just the endpoint height bound.

**Proof.** The difference between kernels is affine on each cell. Thus
\[
 E_m=\sum_{j=1}^{m-1}v_j(\delta B_{j-1}+\delta A_j)+v_m\delta B_{m-1}.
\]
Set \(b=u-d\), so \(\delta B_{j-1}+\delta A_j=r_j-\Delta b_j\). For \(m=n\) the second differences in the sum can be moved from \(b\) to \(v\), since \(b_0=v_0=b_{n-1}=b_n=0\). The resulting term at each index satisfies
\[
 b_j(\beta_j(y)-\beta_j(x))
 \le u_j\beta_j(y)+U(-\beta_j(y))_+
 =u_j(\beta_j(y))_++(U-u_j)(-\beta_j(y))_+ .
\]
Here \(d_j\beta_j(x)=0\) and \(u_j\beta_j(x)\ge0\). The last boundary term has magnitude at most \(W_n\), giving the result by nonnegativity of each \(\eta_j\).

There is another useful way to end the sum. For \(h\le m<n\) include \(v_m(\delta B_{m-1}+\delta A_m)\) and subtract \(v_m\delta A_m\). Now \(b_m=b_{m+1}=0\), so exactly the same calculation gives
\[
                         E_m\le R-v_m\delta A_m. \tag{R}
\]

## A geometric terminal bound

Here is an optional test for the cells \(h,\ldots,n-1\). On each such cell let \(a,b\) be the two roots of the trial, in local coordinates. Check
\[
 .24\le a\le.26,\qquad .74\le b\le.76,\qquad
 q=p(j+1)\ge .98\,p(j)=.98Q .
\]
Only the proposed arcs are tested. If all these tests pass, set \(Z=(4/5)^{n-h}W_n\). Then
\[
 \boxed{\quad E_h\le R+ Z\min\left\{1,\frac{40 Z}{p(h+1)(b_h-a_h)}\right\}.\quad}
\]
Here \(a_h,b_h\) denote the trial roots on cell \(h\). In particular the boundary allowance is at most \(Z\), even when the tail retains most of its mass. Failure of the optional test leaves the preceding certificate valid.

**One-cell comparison.** We first prove that \(v_j\delta A_j<0\) on a tested cell implies \(|v_{j+1}|>(5/4)|v_j|\), with opposite signs at the two endpoints. Write \(Y\) for the trial cell, \(L=9/4,\ c=5/4,\ s=1/L\). The affine tilt \(1-Lt\) has endpoint values \(1,-c\). We show that for any \(w>0\) adding \(w(1-Lt)\) increases the left sign moment strictly, and subtracting it decreases that moment strictly. The implication follows by monotonicity of the moment in each endpoint, since \(K_x=Y-(1-t)v_j-tv_{j+1}\).

Both tilted cells are negative at \(s\). Write \(l,r\) for the endpoints of the negative interval of the tilted cell, including \(0\) or \(1\) if an outer arc is missing. The comparison
\[
 \frac q2 |(t-a)(t-b)|\le |Y(t)|\le\frac Q2 |(t-a)(t-b)|
\]
follows by subtracting the quadratics with these roots and curvatures \(q,Q\). The direction of the signed inequality reverses outside the two roots.

For subtraction, \(l\le a<s\le r\le b\). If \(l=0\), the left arc loses weighted area at least \(.24-.24^2/2>(1-s)^2/2\), which suffices. Otherwise the root estimates give
\[
 a-l\ge\frac{2w(1-La)}{Q(b-a)},\qquad
 b-r\le\frac{2w(Lb-1)}{q(b-a)} .
\]
Indeed \((1-Lt)/(b-t)\) is decreasing for \(t<b\), and \((Lt-1)/(t-a)\) is increasing for \(t>a\). The average left weight on \([l,a]\) is at least .74 and that on \([r,b]\) is at most \(1-(s+.74)/2\). The required strict loss follows from
\[
 .98\cdot.74(1-L\cdot.26)>(L\cdot.76-1)(1-(s+.74)/2).
\]

For addition, \(a\le l<s<b\le r\). Suppose the left moment does not increase. The possible loss on the right is at most \(.26^2/2\), so
\[
 l-a\le .26^2/(2-.26-s)<.053,\qquad l<.313.
\]
By the same root estimates and monotone quotients,
\[
 l-a\ge\frac{2w(1-L\cdot.313)}{Q(.76-.313)},\qquad
 r-b\le\frac{2wc}{q(1-.26)} .
\]
The second inequality holds also if \(r=1\), since then \(Y(1)\le cw\). The left gain strictly exceeds the right loss by
\[
 .98(.74-.053/2)(1-L\cdot.313)/(.76-.313)>.26c/.74 .
\]
This contradiction proves the comparison.

**Propagation.** If \(E_h>R\), then (R) and monotonicity of \(E_m\) force \(v_m\delta A_m<0\) at every tested cell. Thus \(|v_h|\le Z\) and \(|v_{h+1}|\le5Z/4\). Equation (R) at \(h\) gives the first bound \(E_h\le R+Z\). On that cell a sign mismatch requires \(|Y|\le5Z/4\). With \(g=b_h-a_h\), one of the distances to the roots is at least \(g/2\), hence the other is at most \(5Z/(p(h+1)g)\). The union of the two resulting intervals has length at most \(20Z/(p(h+1)g)\). The sign moment difference is at most twice this length. Substituting into (R) gives the advertised refinement. If \(E_h\le R\) it already holds.

## Turning the budget into strict decisions

Use either certified upper bound \(E\) for \(E_h\). For \(j<h\), put \(q_j=p(j+1)\). The length \(\mu_j\) of the sign disagreement set on cell \(j\) satisfies
\[
 \mu_j\le L_j=\min\{1,\ 2(E/q_j)^{1/3}\}.
\]
When the trial cell has two roots separated by \(g_j>0\), one may also take the minimum with \(4\sqrt{E/(q_jg_j)}\).

**Proof of the length estimates.** For any measurable subset \(S\) of length \(\mu>0\) in a unit cell, every twice differentiable \(f\) with \(f''\ge q>0\) satisfies
\[
 \int_S |f|\ge q\mu^3/32 .
\]
To see this, write \(F(t)=|S\cap[0,t]|\). Under Lebesgue measure restricted to \(S\), this continuous distribution function sends mass to ordinary Lebesgue measure on \([0,\mu]\). Choose a consecutive half of the mass with half of the first moment. Indeed, as the interval \([z,z+\mu/2]\) in mass coordinates slides from the left to the right, the integral of \(t\) over its preimage in \(S\) varies continuously from at most half to at least half. Choose \(a,b\) with \(F(a)=z,\ F(b)=z+\mu/2\). The sign that is negative on \((a,b)\) and positive outside annihilates every affine function on \(S\). Subtract the chord of \(f\) through \(a,b\) and compare with curvature \(q\). Since \(F\) is 1-Lipschitz,
\[
 \begin{aligned}
 \int_S|f|&\ge \tfrac q2\int_S |(t-a)(t-b)|\,dt\\
 &\ge \tfrac q2\int_0^\mu |(u-z)(u-z-\mu/2)|\,du\\
 &=\tfrac q2\left(\mu^3/16+\mu(z-\mu/4)^2\right).
 \end{aligned}
\]
Apply this to both kernels on the disagreement set, giving \(\eta_j\ge q_j\mu_j^3/8\). For the second bound the trial magnitude is at least \(q_j g_j/4\) times the distance to the nearer root. The integral of that distance over the set is at least \(\mu_j^2/8\), by integrating the lower bound \((\mu_j-4t)_+\) on the measure with distance greater than \(t\). Hence \(\eta_j\ge q_jg_j\mu_j^2/16\).

For \(1\le i<h\) put \(\widehat d_i=(F_i(y))_+/2\). Then
\[
        \boxed{\ |d_i-\widehat d_i|\le L_{i-1}+L_i.\ }
\]
This follows because each sign moment changes by at most twice the disagreement length. Intersect with \([0,U]\) and any other proven bounds. A lower endpoint strictly above \(D\) certifies inclusion. An upper endpoint at most \(D\) certifies exclusion.

**Exact zeros.** At zero noise the following extra test is useful. For each cell set \(H_0=0,\ H_j=\max(m_{j-1},2m_j)\) for \(j\ge1\). The true kernel is Lipschitz on cell \(j\) with constant at most \(P_j=p(j)+H_j+H_{j+1}\) by the chord slope and variation of the derivative. Choose a sign-changing trial root \(a\) with a sign interval of length \(\rho>L_j\) on both sides. On each side there must be a point of agreement of nonzero signs, so the true kernel has a zero within \(\rho\) of \(a\). Consequently
\[
 |(1-a)v_j+av_{j+1}|\le P_j\rho.
\]
Starting from \(V_0=0\), propagate upper bounds \(V_j\) on \(|v_j|\) using
\[
 V_{j+1}=(P_j\rho+(1-a)V_j)/a .
\]
Always take the minimum with \(W_{j+1}\). If no usable root is available use \(W_{j+1}\) alone. Two usable roots on a single cell also allow an independent restart by bounding the two endpoints of the affine difference from its values at those two roots. Thus
\[
 \beta_i(y)>V_{i-1}+2V_i+V_{i+1}\quad\Longrightarrow\quad d_i=0
\]
by strict positivity of the true tap and complementarity. A positive lower bound on \(x_i\) also suffices. All inequalities involving a computed root can be tested on a certified bracket.

**Completeness away from ties.** Fix \(h\) beyond the entire moment candidate set. As \(n\) increases one may approach the exact heights and depths on the first \(n\) cells by rational proposals. On fixed finite records the sign moments are continuous because positive curvature rules out identically zero cells. At the exact data \(R=0\) and \(W_n\to0\) as \(n\to\infty\). Thus proposals exist with arbitrarily small budgets. They can be found in principle by enumerating finite rational lists and test precisions together, using only the first certificate. Sign integrals can be enclosed by subdividing the cell, charging the full possible contribution on unresolved subintervals. As enclosures improve the measure of the unresolved set tends to zero since the at most two zeros have measure zero. At any fixed cell true interior crossings exist and are simple. Along sufficiently accurate proposals the extra root tests therefore also allow arbitrarily small \(V_j\) at every fixed index. Every required decision can consequently be certified at positive \(D\) when there are no exact ties at candidate indices, and at \(D=0\) when every inactive candidate has strictly positive tap. Exact equalities or zero-depth zero-tap degeneracy may need other arguments. The enumeration establishes existence of finite certificates under these conditions. Its work bound is not meant as a practical solver estimate.

## Why the geometric test is available on slow tails

The test can be guaranteed to have successful proposals without waiting for the slowest pole to decay appreciably. Suppose that at some \(k\ge0\)
\[
             p(k+1)\ge(1-\delta)p(k),\qquad \delta=1/20000 .
\]
Then every true cell from \(h=k+41\) onward has roots strictly inside the two test intervals. In particular for any finite \(n>h\) one can attain arbitrarily small residual \(R\) and pass the geometric test simultaneously. Taking \(W_n\le3p(h)\) then gives a boundary allowance at most \(3p(h)(4/5)^{n-h}\). The statement bounds the required number of additional cells, with no assertion of computational work independent of the conditioning of individual proposals.

**Proof.** By log convexity the same density ratio bound holds from \(k\) onward. Thus \(R_j=m_{j-1}/m_j\le(1-\delta)^{-2}\) for \(j\ge k+1\), by bounding the two moments by half the density at their outer endpoints. The local drop test excludes every depression from \(k+3\) onward.

Put \(p_j=p(j)\), \(z_j=x_j-3p_j/32\). The height bounds give \(|z_j|/p_j\le1\) for \(j\ge k+3\). Fix \(j\ge k+4\) with \(|z_j|\ge25\delta p_j\). At least one neighboring displacement must have magnitude greater than \(1.20|z_j|\). Otherwise measure each incident cell outwards from \(j\) and compare its kernel with the nominal quadratic
\[
                  Y(t)=p_j(3/32-t(1-t)/2).
\]
On either side the difference from \(Y\) is \((1-t)z_j+t z_{j\pm1}\) plus an error of magnitude at most \((3/16+1)\delta p_j t\). Indeed the curvature differs from \(p_j\) by at most \(2\delta p_j\), the integrated Green kernel is \(t(1-t)/2\), and only the far nominal endpoint changes. This error is smaller than \(.05|z_j|t\) for \(t>0\). If \(z_j>0\), both cells therefore lie above or on \(Y+|z_j|(1-9t/4)\), and for \(z_j<0\) they lie below or on \(Y-|z_j|(1-9t/4)\). The nominal roots are \(1/4,3/4\), with zero left sign moment. The one-cell comparison shows that both outgoing left sign moments have the strict sign of \(z_j\). Their sum must be zero by balance, a contradiction.

Consequently the normalized discrepancy \(|z_j|/p_j\), when at least \(25\delta\), has a neighbor larger by a factor exceeding \(1.19\). Following these increases cannot revisit an index or continue indefinitely by boundedness. It must reach \(k+3\). Thus for \(j\ge k+41\),
\[
 |z_j|/p_j\le \max\{25\delta,(1/1.19)^{38}\}<.0015.
\]
On the right cell the kernel now differs uniformly from the nominal quadratic by less than \(.002p_j\). At \(.24,.26,.74,.76\) the nominal values have signs \(+,-,-,+\) and absolute values at least \(.00245p_j\). The roots therefore pass both strict tests. The exact finite restriction has zero residual, and continuity permits rational approximations with \(W_n\le3p(h)\) retaining the strict tests.

**Uniform truncation corollary.** Fix any certified \(h_0\ge1\) beyond all depressions. For \(n\ge h_0+42\) and any \(\epsilon>0\), there exist proposals and a choice of certificate bounding
\[
               E_{h_0}<\epsilon+
                 3p(h_0)(1-\delta)^{n-h_0-41}.
\]
If the slow ratio condition first holds at \(k\in[h_0,n-42]\), use the geometric certificate from \(h=k+41\), since \(p(h)\le p(h_0)(1-\delta)^{k-h_0}\) and \(4/5<1-\delta\). Also \(E_{h_0}\le E_h\). If there is no such \(k\), then \(p(n-1)\le p(h_0)(1-\delta)^{n-h_0-41}\), and the first certificate with \(W_n\le3p(n-1)\) suffices. In both cases take the residual smaller than \(\epsilon\). One can simply test the available cuts and the first certificate in parallel. No exact decision of equality in the slow ratio condition is needed. The rate in this uniform guarantee is conservative.

## An explicit finite accuracy guarantee

The uniform bound yields a finite procedure even if all practical proposals fail. Let \(0<\tau\le1\) be the requested depth accuracy. Take \(h_0>\max(C\cup\{0\})\) and choose
\[
 n\ge h_0+42,\qquad
 (1-\delta)^{n-h_0-41}<\tau^3/768.
\]
We exhibit a finite search that gives \(E_{h_0}<p(h_0)\tau^3/64\). Then the two incident cells of any candidate have \(q_j\ge p(h_0)\), so the absolute depth error is less than \(\tau\). This bounds the number of extra cells independently of the rates.

Choose rational \(0<\eta<\tau^3 p(h_0)/(25600n p(0))\), and rational \(0<\zeta\le\eta^2 p(n)\). For heights use a mesh of spacing at most \(\zeta\) between rational bounds covering \([-p(0),p(0)]\). For the trial depths use spacing at most \(\eta\) in \([0,U]\), with both endpoints included. Pin the required zeros, in particular every depth from \(h_0\) onward. Try all these finite proposals, the basic certificate and every available geometric cut, increasing the test precision in parallel.

To verify termination, approximate the actual arrays with these meshes. On a cell the kernel changes by at most \(\zeta\). On the mismatch set the sum of the two absolute kernel values is at most \(\zeta\). The two curvature bounds above thus give \(p(n)\mu^3/16\le\zeta\mu\), so \(\mu\le4\eta\). Each residual has size at most \(20\eta\), since the two sign moments each change by at most \(8\eta\). We have \(W_j\le3p(0)\), the tap change is at most \(4\zeta\), and the true taps lie in \([0,5p(0)]\). At a true positive tap the trial depth is at most \(\eta\). At a true zero tap the trial tap magnitude is at most \(4\zeta\). It follows directly that \(R\le100n p(0)\eta\). Further \(W_n\le3p(n-1)\). In the slow case the strict test signs persist, since the proof leaves margin at least \(.00045p(j)\) at the four trial coordinates and \(\zeta\le\eta^2p(j)\). Test the four signs directly, avoiding exact comparisons of roots. The preceding corollary gives the claimed strict energy target, with room for outward rounding. The exhaustive search is a termination guarantee. Its mesh size can be prohibitive. The implemented alternating-corner check is the practical alternative.

For arbitrary computable real widths an exact decision at all ties is impossible in the usual approximation-oracle model. Fix a computable bank with a certified positive depth \(d_i\). The accuracy procedure makes \(d_i\) computable. Querying at \(D=d_i-\epsilon\), for computable \(0\le\epsilon\le d_i/2\), would decide strict positivity of \(\epsilon\). A program that halts after \(t\) steps could encode \(\epsilon=c2^{-t}\), with rational \(0<c<d_i/2\), and zero for nontermination. This is computable to every prescribed accuracy by bounded simulation. This limitation concerns the general real-input model. It does not establish undecidability for rational rates, amplitudes and widths.

