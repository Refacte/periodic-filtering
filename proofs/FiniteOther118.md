# The degree-229 finite recurrence and its transposed row

This check concerns the radius \(r=2^{-14}\) and the signed variable \(Z=-\epsilon\), with \(\epsilon=r\xi\). The algebra of mesh jets modulo \(\xi^{230}\) has the sum norm. Vectors and matrices use the maximum norm and maximum absolute row sum, respectively. The source is [transpose118](../computations/transpose118.py). This finite argument assumes the independently established terminal estimate at \(J=2450\) in the critical moving frame, with the identification of the selected physical orbit. Here that estimate is \(10^{-53}\) relative to the exact spatial polynomial of degree 269, uniformly in the required position neighborhood \(\|y\|\le3\). The finite computation cannot supply this input.

## 1. Reading the proposals and checking the time

The serialized centers through degree 62 at \(2^{-18}\) are multiplied in slot \(j\) by \(2^{18j}r^j\). Taking the dyadic midpoint before this multiplication defines a proposal. Its discarded radius and any original Newton iteration error need no allowance because the equations are evaluated subsequently at exactly that proposal. This applies also to the constant frame \(P\) used here, which is measured with its inverse. The chart and parameter data instead have scale \(2^{-16}\) in the cache. They must retain the ball enclosures from that calculation. Only their first 63 entries are used. In the notation below a bar denotes these low-degree parameter and chart polynomials padded with zeros, never a claim that the omitted coefficients vanish.

By the absolute coefficient enclosure at .01 in [gauge117.log](../computations/gauge117.log),
\[
 \|\alpha-\bar\alpha\|,\ \|\sigma-\bar\sigma\|
 \le 2(r/.01)^{63}/(1-r/.01)<7\cdot10^{-140}.
\]
For chart values at any \(\|s\|\le.023\) the missing mesh slots cost at most
\[
 .068(.023/.014)^{269}\frac{(r/.005)^{63}}{1-r/.005}<2\cdot10^{-64}
\]
by Theorem 164. This uses the individual supremum bounds there. The code also checks that the retained chart has absolute norm below one on .04.

For \(\|u-J\|\le.12J\) one has \(\|hu\|\le x=.15(1.12)\), using \(Jr/(1-r)<.15\). The map that solves
\[
 F_\sigma(u)=\log(1+hu)/h+\sigma\log((1+hu)/u)=J+y
\]
via \(u\mapsto u+J+y-F_\sigma(u)\) has gain at most \((x+2/(.88J))/(1-x)<.21\). The relative displacement bound for the map is
\[
 1.12\left(\frac x2+\frac{x^2}{3(1-x)}\right)
 +\frac{3+2(\log J-\log .88-\log(1-x))}{J}<.115.
\]
The separate denominator 3 for the powers after the quadratic term is useful. This proves the self-map and \(\|s\|\le 1/\sqrt{.88J}<.022\) with \(s=u^{-1/2}\), positive sign since \(J\) is even. The logarithm may be split using the scalar value \(J\) and the two near-one series. Both logarithms stay on the local branches.

The logarithmic quotient is evaluated with one more mesh slot. In computing the coefficient of degree 230 of \(\log(1+hu)\) it suffices to know \(u\) and \(h/\epsilon\) through degree 229. The outer \(r\xi\) supplies the extra slot, and the constant log coefficient vanishes identically. Returning to degree 229 after stripping and dividing by \(h/\epsilon\) is exact in the quotient. The Newton center passes the .1 test and the original residual with \(\bar\sigma\) costs below \(10^{-80}\). With the true \(\sigma\) it has residual below \(2\cdot10^{-80}\) because the log norm is below 9. Thus it is the actual large time root at position \(y+\rho\) with \(\|\rho\|<2\cdot10^{-80}\).

Since \(F'_\sigma(u)=(1-\sigma/u)/(1+hu)\), the signed state argument has position derivative \(-s(1+hu)/(2(u-\sigma))\). Using \(\bar\sigma\) instead in this formula at the same \(u\) changes the derivative by less than \(10^{-140}\), by the inverse difference identity and \(\|1/(u-\sigma)\|<.001\). The polynomial derivative on .023 costs less than 100 by Cauchy on .04. For the composition with the time solution use Cauchy in the position, where there is room for at least a half-unit radius since the position has norm below two. Its polynomial value is bounded by one. The terminal value and slope errors from the shifted position and the derivative substitution together cost less than \(10^{-76}\) for perturbations below .01. The quadratic term in a position displacement of norm at most \(d\le .01\) costs less than \(5d^2\).

Consequently for the choice \(d=10^{-42}\), in the finite frame, the true displacement at the terminal is of the form
\[
  e_J=z_J+p_J\delta+\eta_J,\qquad
 \|\eta_J\|\le 10^{-52},\quad \|\delta\|\le d.
\]
Indeed the infinite input costs at most \(3\cdot3\cdot10^{-53}\), and the chart truncation and time errors each cost their value bounds times at most three. The infinite-end error need only be bounded uniformly. No differentiation of this error is used here.

## 2. Signs, regular sites and the fold

Use \(x_i\) for the polynomial proposals and \(x_i+P e_i\) for the true state at a perturbed position. At a regular site let \(C,D\) be the current and delayed Jacobians for the unscaled rows, computed at \(\bar\alpha\). Write \(Q=P^{-1}C^{-1}\). The residuals are \(g+G,f-F\). Their affine solve gives
\[
 z_i=Q(-g-G,F-f)^t,\qquad
 U_i=Q\,\operatorname{diag}(-1,1) D P,\qquad
 e_i=z_i+U_i e_{i+1}+\eta_i.
\]
In the script \(p_i=U_i p_{i+1}\) is called dy and \(b_i=z_i+U_i b_{i+1}\), \(b_J=z_J\), is called rhs. Thus the affine response is \(b_i+p_i\delta\). The last terminal slope must be included when bounding all the \(p_i\).

Let \(V\le10^{-8}\) bound the framed displacements. The omitted regular terms after \(Q\) cost at most
\[
            A=10^9 V^2+10^{-126}
\]
and have Lipschitz bound \(2\cdot10^9 V+10^{-115}\) in the global maximum norm. For the quadratic term the physical displacements cost at most \(3V\), each summed Hessian costs \(10^4\) as in [BridgeReview118](BridgeReview118.md), and \(Q\) costs below 3000. Thus the two blocks cost at most \(3000(2\cdot10^4)(3V)^2\). For the parameter change take an additional complex radius .001 in the rate about its low polynomial. Its absolute norm remains below one, since \(.95<\alpha_c<.958\) and the nonconstant part at \(r\) costs at most \(.01245(r/.01)/(1-r/.01)<.0001\). On this disk the hyperbolic tangent and the delayed exponential remain below .8 and .03 using the ordinary exponential series. The residual and state derivative matrices cost below \(10^5\), by the integral representation at removable width zeros. Cauchy in the rate with the \(7\cdot10^{-140}\) input error gives the stated additive bounds, including the preconditioner. The real constant terms remain on the selected branch by the strict determinant and state margins of the regular test as in the proof of Theorem 165.

The gain from a terminal vector is bounded by products of the \(U_i\). For any subblock accumulated in descending indices, write \(L\) for its product and \(C_b\) for its unit-forcing cost. Adding a site on the left replaces \(L\) by \(U_i L\) and \(C_b\) by \(1+\|U_i\| C_b\). A completed older block with accumulated gains \(P_o,C_o\) thus gives gains \(\|L\|P_o,\ C_b+\|L\|C_o\). The program takes maxima at every intermediate site, and restarts the block every 16 steps. This protects the signs in each product until the block norm is taken. Denote the resulting maxima by \(P_*,C_*\).

At the fold the numerator of the derivative in \(T\) at fixed position is \(D_0=v f_T+w f_w\), \(v=2+\chi-T\), \(w=(2+\chi-G)/v\). The denominator \(v\) is a unit. In the two outputs \(f-F,D_0\), the delayed columns have partials \(g_1=-f_w/v,\ g_2=-(D_0)_w/v\) in \(G\), and \((-1,0)^t\) in \(F\). The \(T\) column has partials \(D_0/v,\ (D_0)_T+(D_0)_w w/v\), as verified by independent expansion in [FiniteCheck114](FiniteCheck114.md), lines 53–64. Hence the code uses the correct matrices
\[
 H=\begin{pmatrix}g_1&-1\\g_2&0\end{pmatrix}DP,\qquad
 M=[H p_1,\ t],\qquad I_0=M^{-1}.
\]
The affine slope and \(I_0\) refer to this polynomial center. Write \(f_0\) for the two residuals at the center, before adding \(H b_1\). The remaining fold error, excluding the full \(H e_1\) and linear fold-center term, has bound
\[
 A_0=10^{20}(3V+d)^2+10^{-110}.
\]
This follows by Cauchy on the radius \(10^{-7}\) state and fold disk of FiniteCheck114, for \(3V+d<10^{-8}\). The same disk also allows a rate perturbation \(10^{-7}\). The perturbed denominator is still invertible with inverse norm below two, both residuals cost below \(10^4\), and the omitted rate tail times the corresponding Cauchy bound fits \(10^{-110}\).

## 3. Closing both nonlinear systems

The following numbers are upper bounds, deliberately rounded away from the observed estimates. The maxima \(P_*,C_*\) use all states, and \(p_J\) is included separately by the terminal check.
\[
\begin{array}{lll}
 P_*<150000,& C_*<1.1\cdot10^8,& \|z_J\|<2\cdot10^{-82},\\
 \max_{i<J}\|z_i\|<10^{-80},&
 \max_{i\le J}\|p_i\|<.09,&\|b_1\|<10^{-80},\\
 \|f_0\|<4\cdot10^{-80},&\|H\|<10,&\|I_0\|<8 .
\end{array}
\]
Here \(\max_{i<J}\) is over the regular rows \(1,\ldots,J-1\). Take
\[
     d=V=10^{-42},\quad E=10^{-52},\quad
     \rho=1.6\cdot10^{-47}.
\]
For each fixed \(\|\delta\|\le d\), use a ball of radius \(\rho\) about the stacked affine states \((b_i+p_i\delta)\) including \(J\). Indeed
\[
 \max_i\|b_i\|\le P_*\|z_J\|+C_* \max_{i<J}\|z_i\|
     <1.11\cdot10^{-72},\qquad
 1.11\cdot10^{-72}+.09d+\rho<V.
\]
Freeze the nonlinear remainders at a point of this ball and solve the exact linear triangular recurrence with these remainders as additive inputs. The terminal contribution is prescribed by the position, hence has zero variation in the stacked states. The departure from the affine model costs
\[
 P_* E+C_* A<\rho,\qquad
 C_*(2\cdot10^9 V+10^{-115})<10^{-24}.
\]
The second inequality bounds the Lipschitz gain of this map. This verifies existence and uniqueness in the ball without estimating the solution by the product of all individual transfer norms. Holomorphic dependence on the position holds by uniform contraction and the given holomorphic terminal jets.

Write \(\Delta=(\delta,\nu)\) for the position displacement and fold center displacement. For \(\|\Delta\|\le d\), the exact eliminated equations have the form
\[
 0=f_0+M\Delta+H b_1
     +H(e_1-b_1-p_1\delta)+\eta_0,\qquad \|\eta_0\|\le A_0.
\]
The fixed point map after isolating \(M\Delta\) and multiplying by \(-I_0\) has norm bounded by
\[
 8\left(4\cdot10^{-80}+10\cdot10^{-80}+10\rho+A_0\right)
 <1.3\cdot10^{-45}
\]
on this entire complex ball. Restricted to the half ball it is a self-map with gain below .0026 by Cauchy on complex lines. Its unique solution has norm below \(1.3\cdot10^{-45}\). The real scalar solution lies inside the preceding stationary collar by the verified proposal bounds. The actual equations use exactly the selected large-time branch, the same negative-determinant regular branches and the stationary fold. Thus the previous scalar uniqueness and triangular inversion identify the coefficients. In particular the finite proof never needs convergence of the whole formal series.

## 4. Exact row identity and charges

Put \(h_e=h/\epsilon\), \(u=(1,0)\), and define the rows
\[
 R_1=-\tfrac12 h_e u I_0 H,\qquad
 R_{i+1}=R_i U_i\quad (1\le i<J).
\]
The forward affine residual \(b_i=z_i+U_i b_{i+1}\) gives by telescoping
\[
 R_1 b_1=\sum_{i=1}^{J-1} R_i z_i+R_J z_J .
\]
The implementation starts with bias \(-h_e u I_0 f_0/2\), adds \(R_i z_i\) before multiplying by \(U_i\), and finally adds \(R_Jz_J\). Denote this whole polynomial by \(D_{\rm adj}\). The forward version adds \(R_1 b_1\) to the initial bias. Equality is an algebraic identity. Overlap of the two computed intervals in every degree is an additional consistency check. In the coefficient basis, taking degree \(k\) of a row product pairs the input slots with the row in reverse order \(k,k-1,\ldots,0\), which is the transpose of the lower-triangular convolution map. The products in series notation implement both terminal coefficient rows without an explicit matrix of size \(230\) per state component.

The same substitution for the true states yields the exact difference
\[
 \tfrac12 h_e(y+\delta)-(\tfrac12 h_e y+D_{\rm adj})
 =\sum_{i=1}^{J-1} R_i\eta_i + R_J\eta_J
       -\tfrac12 h_e u I_0\eta_0 .
\]
Use the numerical bounds \(\sum_{i<J}\|R_i\|<6\cdot10^7\), \(\|R_J\|<62000\), and \(\|h_e\|/2<.501\). The norm of this difference is below
\[
       6\cdot10^7 A+62000 E+.501\cdot8 A_0<6.21\cdot10^{-48}.
\]
This is an output estimate after the state inclusions. The input with the largest allowed contribution here is the terminal uncertainty.

For \(j=n-1\) the multiplier of the extracted coefficient is
\[
 \lambda_j=\frac{(2\pi^2)^j 2^{14j}(j-1)(j-2)}{(j-1)!\,227\cdot226\,b}.
\]
The powers of two unscale the input \(\xi\). The sign factor is \((-1)^{n+1}=(-1)^j\) by the minus sign in the stationary part and \(Z=-\epsilon\). Thus the two linearized readouts have opposite prefactors. Each readout has absolute value below \(10^{440}\) by the actual calculation. The scale bounds for \(j=228,229\) are respectively \(6\cdot10^{808},9\cdot10^{811}\). The subtracted comparison has size below 40 at both orders, by the gauge calculation. Adding these three absolute contributions gives
\[
 \boxed{|S_{225}|<4\cdot10^{761},\qquad |S_{226}|<6\cdot10^{764}.}
\]
These are still much too wide to decide either comparison. In particular even the sign of a linearized output cannot be attributed to the true coefficient when the error bound is so much larger.
