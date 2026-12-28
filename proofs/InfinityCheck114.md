# Infinite tail in Theorem 140

This audit uses the line numbers in [Prefix113.md](Prefix113.md), and Sections 550 and 551 of [Bounds113.tex](../paper/Bounds113.tex). The [program](../computations/prefix113.py) checks finite inequalities. The passage from a formal truncation at infinity to physical coefficients also requires a mathematical argument. Parts 3–5 below give a second such argument using a dyadic sequence of terminal sites and only a fixed spatial chart. It avoids the complex tree construction, including any assertion about order of vanishing after a primitive.

The original tail estimate survives. There is substantial spare room in the linear transfer. With the same inputs one can replace \(1+40/j\) by \(1+8/j\). A literal reuse of the original auxiliary degree 150 would **not** justify the same argument for a chart of degree 199. The replacement below covers both degrees.

## 1. Algebra and chart, lines 9–44

Write \(K\) for the last retained mesh degree and \(L\) for the last spatial degree. The pairs considered here are \((K,L)=(14,129),(24,199)\). Set
\[
 p=(L-1)/2,\qquad N=2450,\quad r=2^{-24},\qquad a_j=Nr/j.
\]
All numerical statements about the second pair require the same finite chart checks at the higher orders. Merely increasing the declared precision would not certify them.

**9–25.** The algebra \(\mathbb C[\epsilon]/(\epsilon^{K+1})\) with norm \(|z|_a=\sum|z_i|a^i\) is complete and submultiplicative by convolution. The following estimates require the checked inequalities \(|\sigma|_r<2\), \(|\alpha-\alpha_0|_r<2r\), and a position polynomial \(|y|_r\le3\). The nonconstant contribution to the rate bound scales by \(a_j/r\). In the test subtracting a constant midpoint also bounds the nonconstant contribution, and the critical constant itself is fixed exactly by its equation. Also
\[
 |h|_{a_j}\le a_j/(1-a_j)<0.00015/j,\qquad h=-\log(1-\epsilon).
\]
For the time equation of line 18, on \(|u-j|_{a_j}\le .02j\) one has \(|u^{-1}|\le1/(.98j)\) and \(|hu|\le .000153\). The iteration of line 23 has derivative \((hu+\sigma/u)/(1+hu)\), with norm below .002. The nonconstant log series for \(u/j\) costs at most \(-\log(.98)\). The log series for \(1+hu\) costs at most \(-\log(1-.000153)\). Together these are below .022. The removable difference \(u-\log(1+hu)/h\) costs at most \(1.02j(.000153)/(1-.000153)<.001j\). The self-map inequality follows at 2450 and improves as \(j\) increases. The inverse square root costs at most \(1/\sqrt{.98j}\).

The two adjacent radii must be distinguished. The scalar constant at \(j+1\) is the large root reached by the step at \(j\). Indeed the near-one ratio branch below preserves the logarithms and at zero mesh the large real root is uniquely determined near \(j+1\), extending to \(|y|\le3\) by holomorphy. At that constant the time equation derivative \((1-\sigma/u)/(1+hu)\) is a unit. Hence the shifted jet and the jet from the next time solve agree coefficientwise. The radius change for an unknown delayed error is still necessary.

**27–38.** The column recurrences in [rawlog103.py](../computations/rawlog103.py) implement the pole factors \(d_i=\lfloor(i-1)/2\rfloor\). The convolution multiplier is \(\epsilon^{d_n-d_i-d_{n-i}}\), equal to one for even \(n\) and odd \(i\), and \(\epsilon\) otherwise. At odd \(n>1\) the common factor is removed from both right sides and determinant. The odd determinant has a simple zero by the two-root pencil factorization in [Identity-review105](Identity-review105.md), Part IV. With the signed chart argument \(\ell_*s(1+s^2/h)^{-b}\), degree \(i+2k\) has common pole \(d_{i+2k}=d_i+k\). This gives precisely the update in the nested loop for the chart. The cubic normalization uses the already scaled \(T_3=\epsilon t_3\), hence \(\ell_*^2=b/((h/\epsilon)T_3)\). In the multiplier code \(Z=-\epsilon\), so the even coefficient of degree \(2i\) in the auxiliary square root variable acquires \((-1)^i\). No divisor is justified by an interval merely containing zero. The exact removability, coefficient identities and the positive square-root choice use [Cycle104](Cycle104.md) and [Identity-review105](Identity-review105.md).

For the original code, 155 raw slots allow the 64 successive odd divisions. The auxiliary beta code has mesh degree 82 through an order-168 calculation in the square-root variable. The combined chart subtraction therefore still has at least \(83-64=19\) slots available before retaining 15. Check the corresponding slot counts and actual series precision again for any extended run. The two finite bounds needed here for each chart component are
\[
 \sum_{i\le L}|f_i|_r(.23)^i<1,\qquad
 \sum_{i\le L}|f_i-f_i(0)|_r(.04)^i<.02r.
\]
Subtracting \(f_i(0)\) before scaling to \(a_j\) is essential in the second inequality.

**42–44.** Define
\[
 D(w)=\frac{1+\sigma\log w}{1+h\sigma},\qquad
 w=1+(h+s^2)D(w)\operatorname{exprel}(hD(w)),\qquad
 X_h(s)=-s w^{-1/2},
\]
where \(\operatorname{exprel}(z)=(e^z-1)/z\) with the removable value one. This is the signed unit flow, by the time equation. On \(|s|\le.2\) and \(|w-1|\le.1\) the last increment in the implicit equation has norm below .049. Its derivative in \(w\) costs less than .09 using \(D'(w)e^{hD(w)}\). Thus \(|X_h(s)|<.22\) on this disk in the independent scalar variable \(s\). Both polynomial evaluations have norm below one. For the blocks use \(W=1+A\), center \(T\), and
\[
 g=e^{\alpha T}\cosh(\alpha W),\qquad
 b_*=\alpha\int_0^1e^{\alpha T}\cosh(t\alpha W)\,dt.
\]
Their norms are bounded by \(e^3\) here. The second rows before the common division by \(\alpha^2\) are \(g+(\chi-2-T)b_*\) and \(-e^{-4\alpha}(g+(\chi+2-T)b_*)\). The first rows are as in line 85. The residual bound \(10^5\) is ample, including possible equilibrium subtractions. The formal chart solves through spatial degree \(L\) in this algebra, by the fixed-degree identities above. Banach-valued Cauchy and the geometric tail therefore give
\[
 2\cdot10^5 b_j,\qquad b_j=(5.1/\sqrt j)^{L+1},
\]
at the actual \(s_j\). Here \(5.1/\sqrt N<.104\). No common analytic radius in the mesh for all spatial degrees was used.

## 2. Linear and nonlinear estimates, lines 47–68

**47–52.** The matrix estimates in [Infinity100](Infinity100.md) are sums of absolute coefficients. In particular for \(q=\det Q\) the constant dominates the norm of its positive-degree part by more than four. This is sufficient for inversion in the jet algebra. In the first row of \(\operatorname{adj}(Q)V\), subtract \(q\) in the diagonal entry before bounding, using exact cancellation through linear order. The gain is at most \(1+(19/4)|s|^2\). The remaining row costs less than \(1/4\). The entry bounds on \(Q\) give \(\|Q^{-1}\|<2.5\). Also \(\|P\|\le3,\ \|P'\|<3/.27<12\) by the absolute frame test at .27. These are valid even when the argument \(s\) itself is a jet. A bound on scalar function values alone at the same radius would not establish them.

**54.** At \(|s|\le1.02/\sqrt j\), on \(|w-1|\le1.05/j\), the factor after \(h+s^2\) in Part 1 is bounded by 1.002 and has derivative below 2.01. Its fixed point map has gain below \(2.1/j\). Compare it to the critical equation at the same \(s\). The direct \(h\) contribution is at most \(.000151/j\). The change of \(\sigma\) in the numerator costs at most \(4(1.041)(1.051)/j^2\) after multiplication by \(|s|^2\). The denominator and exponential quotient cost together less than \(.001/j^2\), using \(|(1+h\sigma)^{-1}-1|\le 2|h|/(1-2|h|)\) and \(|\operatorname{exprel}(z)-1|\le |z|e^{|z|}/2\). Dividing by \(1-2.1/j\) gives \(|w_h-w_0|<.0023/j\). The square root factor gives \(|X_h-X_0|<.00003/j\).

The critical polynomial through degree 60 agrees with the critical chart by the normalized triangular comparison in [InspectHorn110](InspectHorn110.md). On the relevant disk \(|s|\le1.1/\sqrt j\), its derivative costs at most \(.6/.27\) since \(i(|s|/.27)^{i-1}\le1\). The remainder in the critical polynomial through \(L\) costs at most \((1.1/(.23\sqrt j))^{61}<10^{-12}/j\). Together with the mesh change \(.02a_j\), this proves the asserted state changes below \(.0002/j\). The rate changes by at most \(.0003/j\).

**56–62.** The following derivative estimates sharpen the Lipschitz constant. On the interpolating segments the state norms are below .1, by the .6 bound at .27 and the preceding differences. Use \(|\alpha|<1,\ |\alpha^{-1}|<1.06,\ |\chi|<.8,\ |\chi'|<2,\ |e^{-4\alpha}|<.03\), by the root bracket and the rate bound. For instance integrate \(\chi'=1-\chi^2\) starting from the constant root with a first-exit test at .8. For \(g,b_*\), state derivatives through order two cost at most 4 by the integral representation and \(e^{1.2}<4\). The rate derivative with zero or one state derivative costs at most \(4(2+1.2)=12.8\). The two rate prefactors \(\alpha^{-2},-e^{-4\alpha}\alpha^{-2}\) cost at most 1.13, with derivatives below 2.4. For either second row a first state derivative thus costs at most \(1.13(4.9)4\), a second state derivative at most \(1.13(5.9)4<27\), and a mixed state-rate derivative at most
\[
 2.4(4.9)4+1.13(4.9\cdot12.8+8)<128 .
\]
The polynomial first rows obey these bounds too. The Jacobian row sums are below 45. Its Lipschitz constant in the joint max norm is at most \(4\cdot27+2\cdot128=364<400\).

The current framed change is below \(.36/j\), and the delayed one is below \(.40/j\), including the additional \(45\cdot12\cdot.00003/j\) for the delayed frame. Reserve another \(.01/j\) on both sides for the nonlinear balls. The inverse costs less than three and
\[
 \frac{1+(5.21+2.5\cdot.41)/j}{1-2.5\cdot.37/j}<1+8/j.
\]
This proves the earlier larger allowance as well. The estimate applies to the derivative of the actual backward solve throughout the delayed ball, using the perturbed current inverse.

**64–68.** Put \(W_j=10^9 j b_j\), so \(W_j\) is proportional to \(j^{-p}\). At \(N\), \(W_N<1.2\cdot10^{-116}\) for \(L=129\) and \(W_N<10^{-185}\) for \(L=199\). In particular \(jW_j\) is uniformly tiny. Reembedding the delayed error at the current radius costs \((1+1/j)^K\). In both cases \(p-K\ge50\), hence
\[
 \frac{(1+8/j)(1+1/j)^K W_{j+1}}{W_j}
 \le\frac{1+8/j}{1+50/j}\le1-40/j .
\]
The original weaker estimate with 40 in place of 8 and 8 in place of 40 also holds for \(j\ge2450\). The preconditioned residual costs \(6\cdot10^5 b_j=.0006W_j/j\). Both state perturbations cost at most \(4W_j\), including delayed reembedding. Thus the reserved changes to either framed matrix exceed all the nonlinear contributions to its derivative. With the current inverse frozen at the polynomial center, the nonlinear remainder after inversion costs less than \(10^6W_j^2\) and the derivative in the current error costs less than \(10^6 W_j\), by the Hessian estimates. This gives existence, uniqueness and holomorphic dependence on the input by contraction on each current ball.

For terminal cutoff \(m\) take zero framed error there. From \(m\) back to any fixed site \(j\), the difference generated by another admissible terminal error is at most
\[
 2W_m\prod_{i=j}^{m-1}(1+8/i)(1+1/i)^K
 \le 2W_m(m/j)^{8+K}.
\]
Here both solutions stay in the indicated balls, and convexity permits integrating the derivative over each delayed segment. The bound tends to zero. This proves convergence and uniqueness of the infinite jet orbit **inside the moving balls**. Its identification with the physical coefficients is a separate question.

## 3. A second identification proof, replacing lines 70–76

The original argument uses the signed trees of [Trees110](Trees110.md). The orders asserted for the tree sources are consistent with [Chart110](Chart110.md). At a **fixed** mesh the fast and slow zero-input sources contain \(s^{149}V\), of order at least 150. For the slow primitive take the even part *before* division by the odd generator. The quotient then has order at least 149 and integration restores 150. Incoming fast factors have the same order by induction, including the unary term. At a sufficiently small fixed \(c\) on the stated mesh disks, \(|h|(m+j+C)\le 2c\). The exponentiated obstacle lies inside \(|u|\le 9(m+C)\) for large fixed \(C\) by \(|E_h(w)|\le |w|e^{|hw|}\) and \(|w|\le R+(1+\eta)(m+1)\). This explains the radius \(1/(3\sqrt{m+C})\). For the seed, the preimage
\[
 w=\log(1+hu)/h=j+y+\sigma\log\!\left(\frac u{1+hu}\right)
\]
has real part \(j+O(\log j)\), whereas the negative obstacle has real part at most \(R\). The small scale excludes a second preimage on the obstacle. With the exponential length bound the two sums at the end of line 74 have the indicated orders. To obtain the bound for the state itself, compose the small sums with the state map on the smaller disks, or take jets first in the time and fast inputs and use bounded derivatives of the analytic map. For \(L=129\) these estimates are sufficient. For \(L=199\), repeating the order-150 proof verbatim would give only \(O(j^{-75})\) for the two inputs. That bound alone cannot show entry into an \(O(j^{-99})\) ball. A larger fixed auxiliary degree or the proof below is needed.

Here is a direct alternative. We use the finite analytic coefficients of the chart, the analytic pencil and the selected right germ with the linear normalization of [Regular105](Regular105.md), Part 1. In particular no numerical magnitude for the eventual entrance site into a signed-tree domain will be required.

In Parts 3–5 the symbol \(f_L\) denotes the **actual finite polynomial with coefficients analytic in the mesh near zero**. Its reduction modulo \(\epsilon^{K+1}\) is the polynomial in Parts 1–2. The common mesh disk for the finite list can be arbitrarily small. No convergence in spatial degree at critical mesh is assumed.

Let \(H_h\) be the backward solve near the equilibrium, given by the ordinary analytic implicit function theorem. The center current Jacobian is invertible. Write \(P(s)=P_0+sP_1\) for the critical frame. Use a nearby analytic frame
\[
 \Pi_h(s)=P_0(h)+sP_1,\qquad P_0(0)=P_0,
\]
choosing columns at \(s=0\) to diagonalize \(-D H_h(0)\). The two pencil roots give the distinct eigenvalues \(e^{h/2}, e^{-4\alpha(h)}e^{-h/2}\) for this matrix. The eigenvectors may be continued by the simple spectral projections. Define
\[
 \Psi_h(s,v)=\Pi_h(s)^{-1}
 \left[H_h\big(f_L(X_h(s),h)+\Pi_h(X_h(s))v\big)-f_L(s,h)\right].
\]
By the finite chart equations and analytic inversion, \(\Psi_h(s,0)=O(|s|^{L+1})\) uniformly on a small product disk. At zero mesh the derivative in \(v\) at zero agrees through quadratic order in \(s\) with \(-Q^{-1}V\) of Part 2. Indeed replacing \(f_{60}\) by \(f_L\) changes no coefficient through degree 60 and solving for the exact current state changes its polynomial value by \(O(s^{L+1})\). Consequently the norm of the first derivative row satisfies
\[
 \|(D_v\Psi_h(s,v))_{1,*}\|_1
 \le |e^{h/2}|+5|s|^2+
 O_L\big(|s|^3+|h||s|+\|v\|\big).
\]
For the mixed term, subtract the values at both \(s=0\) and \(h=0\) and use joint holomorphy. Row two of this Jacobian has norm strictly below one by continuity of its value at the equilibrium. The constants in the order symbols can depend on \(L\). All uses below start at a sufficiently large fixed \(J\ge N\), chosen after the finite degree and the bounds on a small analytic neighborhood.

## 4. Real terminal comparison

For real \(y\) in a fixed compact interval about the stationary position inside \((1.8,1.9)\), put \(x=j+y\) and for \(h>0\) set
\[
 d_j=e^{-hx},\qquad \phi_j=(1-d_j)/h,\qquad T_j=d_j/\phi_j .
\]
For \(j\) large and \(h\) small the large real solution of the time equation obeys \(s_j^2\le T_j\). In fact at \(u=1/T_j\) the left side is \(x-\sigma\log\phi_j<x\), since \(\sigma>0,\ \phi_j>1\). The derivative in \(u\) is positive there and thereafter. The selected signs alternate and the step agrees with \(X_h\) by the time equation. Also \(T_j\le1/x\) and \(\phi_j\) is uniformly large by choosing \(J\) large and \(h\) small.

Use the radius \(E_j=D d_j\phi_j^{-p}\) in the \(\Pi_h\) frame, first taking \(D\) large enough for the free term bound in Part 3. The free term costs at most \(C T_j^{p+1}\le (C/D)T_j E_j\) because \(d_j^{p-1}\le1\). For \(\|v\|\le E_{j+1}\) the derivative estimate is at most \(1+.6h+6T_j\). Indeed \(E_{j+1}/T_j\le D\phi_j^{1-p}\) becomes arbitrarily small and the mixed and cubic terms are absorbed by decreasing \(h\) and increasing \(J\). The exact radius ratio gives
\[
 (1+.6h+6T_j)\frac{E_{j+1}}{E_j}
 =(1+.6h+6T_j)e^{-h}
     \left(1+T_j\frac{1-e^{-h}}h\right)^{-p}
 \le 1-.2h-40T_j.
\]
The first-order coefficients on the left at \((h,T_j)=(0,0)\) are \(-.4,6-p\), with strict slack in both cases. This proves invariance and convergence of the backward iteration for fixed small \(h>0\).

The constructed solution is the selected right germ. For fixed positive \(h\), the germ differs from \(f_L(s_j,h)\) by \(O_h(|s_j|^2)\), since the linear coefficient in the exact gauge agrees. More explicitly \(u_j=e^{hx}U_j\) with \(U_j\to h^{-1-h\sigma}\), and the implicit equation for \(U_j\) is analytic at \(d_j=0\) with a nonzero derivative there. Thus the linear center is \(\ell_* h^{(1+h\sigma)/2}=\ell_* h^b\) in the exponential argument. Both corrections are \(O_h(e^{-hj})\) for fixed \(h>0\) on the far tail. On the joining segments the derivative tends to \(e^{h/2}\) in norm and is eventually at most \(e^{.7h}\). Propagating the discrepancy from infinity therefore gives zero. The solution continues backward along the small inverse branch. The comparison used only a fixed positive \(h\) for uniqueness, after uniform invariance was established.

In particular at any terminal \(m\to\infty\) with \(0<h m\le c\) for a small fixed \(c\), the physical discrepancy from the polynomial is \(O(m^{-p})\), uniformly in \(y\). The same radius bounded by a constant times \(j^{-p}\) applies throughout the block \(J\le j\le m\), since \(\phi_j\ge(j+y)/2\) there.

## 5. Holomorphic cutoffs and jet identification

On \(|\epsilon|\le c/m\), \(J\le j\le m\), for any complex \(y\) with \(|y|\le3\), the large time root is holomorphic and \(|s_j|\le1.02/\sqrt j\). This follows by the scalar version of Part 1 after reducing \(c\), using the local analytic \(\sigma\). Here and below \(c\) can decrease by any fixed factor. In particular it can absorb the change from \(\epsilon\) to \(h\). For the complex block choose a tube \(D'j^{-p}\) in the frame \(\Pi_h\), large enough to contain the real solutions of Part 4 and the free residual. The derivative in Part 3 is bounded by \(1+8/j\) for large \(J\) and sufficiently small \(c\). The critical term costs at most \(5(1.02)^2/j\), the change of the constant costs \(O(c/j)\), and the remaining terms are \(o(1/j)\) after fixing \(D'\). The ratio \((1+1/j)^{-p}\) leaves slack at least \(40/j\) for large \(j\). This absorbs the free \(O_L(j^{-p-1})\) with the choice of \(D'\).

At \(m\) use the polynomial itself and transport back to \(J\). Call the resulting state \(Z_m(\epsilon,y)\). This is holomorphic on the preceding disks. For dyadic \(m\), one has
\[
 \|Z_{2m}-Z_m\|\le C_J m^{-p+8}
       \quad (|\epsilon|\le c/(2m)),\qquad
 \|Z_{\rm phys}-Z_m\|\le C_J m^{-p+8}
       \quad (0<\epsilon\le c/m,\ y\ \mathrm{real}).
\]
Both follow by transporting an \(O(m^{-p})\) discrepancy at \(m\), since \(\prod_{j=J}^{m-1}(1+8/j)\le(m/J)^8\). In the first comparison the longer cutoff stays in the same tube through the common terminal. In the second, Part 4 ensures this for the real solution.

Let \(q=p-8\), equal to 56 and 91 respectively. By Cauchy the coefficient of mesh order \(i\) in \(Z_{2m}-Z_m\) is \(O_{J,i}(m^{i-q})\). These bounds sum over dyadic \(m\) for \(i\le K+1<q\). For a small positive \(\epsilon\) take the largest dyadic cutoff \(M\) with \(M\le c/(2\epsilon)\). Each increment with \(2m\le M\) is used inside half its disk. Its remainder after order \(K\) is \(O_J(\epsilon^{K+1}m^{K+1-q})\), summable on the dyadic grid. The omitted coefficient tails after multiplication by \(\epsilon^i\) are \(O_J(\epsilon^q)\), as is the true error at \(M\). This proves that the coefficient limits are the physical asymptotic jets, uniformly for real \(y\) in the chosen interval. Their coefficients are holomorphic in \(y\) on a neighborhood.

For each finite cutoff the reduction modulo \(\epsilon^{K+1}\) at \(J\) is exactly the jet obtained by Part 2 with zero terminal error. At the terminal the states agree by definition. At each step the scalar constant lies on the unique local inverse near the equilibrium, since \(J\) is large. Once that constant is fixed, the triangular jet equations have a unique solution by the invertible current derivative. This identifies the cutoffs even though Parts 2 and 3 use different frames. The convergence estimate of Part 2 now identifies the limit with the enclosed jet at \(J\). Substitution of position jets is legitimate by locally uniform convergence in \(y\), Cauchy on smaller \(y\)-disks and the finite chain rule. At the remaining finitely many regular sites down to \(N\), and subsequently to site one, continue through the critical real branch using the negative determinant and the uniqueness argument of [InspectHorn110](InspectHorn110.md). For \(j\ge N\) the centered state is small and its current determinant has the equilibrium sign by invertibility on the interpolating segments of Part 2. The fixed regular implicit solves preserve a uniform real expansion with analytic coefficient functions. In the stationary system the derivative in the current center holds the delayed data fixed, so a uniform real expansion in the position suffices. Analyticity of the coefficient functions permits the final substitution and the simple stationary inverse selects the fold.

This is an identification argument. The constants \(J,D,D',c\) do not enter the finite error radius \(W_N\). All numerical bounds on that radius use Parts 1 and 2 alone.

## Scope and limitations

The connection to the physical germ requires the finite coefficient identities, critical frame, normalization and regular branch in the cited prior work. This proof avoids the nonzero-mesh contour inversion and the sectorial and signed-tree identification arguments for these low-order jets. The finite numerical descent and the final conversion to physical sign enclosures still require separate checks. Extending \(p\) increases the allowable jet degree in the tail. It does not by itself offset the cost of converting a norm error to an individual coefficient, which grows as \(r^{-i}\).

