# Theorem 85 and an explicit first interval

Proof review. Line references include blanks in [Grid100.tex](Grid100.tex) (G) and [Grid-review100.md](Grid-review100.md) (N). I found no blocking gap in Theorem 85 with the stated prior inputs. The argument below quantifies the first interval, with a separate proof of stability at the critical marginal. The constants are deliberately loose.

## Statement

Use the scaling of [§352](../paper/Transition99.tex), \(t_1=1,\ \epsilon=1-z^2,\ h=n/2=m+q_i,\ q_i=1-i/2,\ i=n\bmod2,\ s=\epsilon h\). Use the weights
\[
 b^\epsilon_n=l^{2q_i}\epsilon^{q_i-1}(q_i)_m/m!,\qquad
 b_i(s)=l^{2q_i}s^{q_i-1}/\Gamma(q_i),\qquad L(s)=s^{\rho s}.
\]
Divide the tilted grid values by \(b^\epsilon_n L(s)\) and their limiting counterparts by \(b_i(s)L(s)\). Denote the normalized odd center and width and even center and width by \(V=(P,A,K,B)\). Bounds on an output at index \(n\) concern its own parity. In \(J\) remove the scalar constant before normalizing.

For \(0<\lambda_c-\lambda\le10^{-35}\),
\[
  (\lambda_c-\lambda)/10<\epsilon<\lambda_c-\lambda,\qquad
  |\alpha-\alpha_c|<3\epsilon .
\]
On \(0<s_n\le10^{-100}\), the following conclusions hold.

* Both normalized pairs for \(a,t\) on the grid and in the limit are bounded by 3 in maximum norm. In the original tilted variables they are bounded by \(10/\sqrt{s_n}\). The limiting normalized \(V\) extends holomorphically to \(|s|\le10^{-96}\) with modulus at most 3.
* For the corrections in G 74–84,
\[
 |V^\epsilon_n-V_i(s_n)-\epsilon d_n|\le10^{260}\epsilon s_n(1+\log n).
 \tag{A}
\]
For normalized \(a,t,J\) the uncorrected sample error is at most \(10^{300}\epsilon\log(e/\epsilon)\).
* The grid coefficients of positive degree of \(a,t,J,-X\) are strictly positive throughout this block. The sign proof works directly at the first points, even if the coarse error bound in (A) is uninformative.

We use the scalar and finite jet identities of [§§322–325](../paper/Onset98.tex) and [§§348–351](../paper/Drift99.tex), the profile boundary data and uniqueness in §§353, 361–362, and the lower bounds for the leading Jacobian coefficients in §359. In particular, the small fractional powers of the mesh have **already** been divided out before using analytic estimates. Neither the qualitative tree moment constant nor the annulus iteration constant enters (A).

## 1. Line audit and finite-index identities

**G 24–42, N 28–53.** The combined grid has spacing \(\epsilon/2\) but each parity has spacing \(\epsilon\). Each nonconstant product has a factor \(\epsilon\) per binary multiplication. For \(n=1\) the discrete odd weight divided by the continuous one is \(\sqrt{\pi/2}\), which prevents a uniform Stirling replacement all the way to zero. More generally the ratio is \(\sqrt h\,\Gamma(m+1/2)/\Gamma(m+1)\). By log convexity of the gamma function this lies between 1 and \(\sqrt{1+1/(2m)}\) for \(m\ge1\). These inequalities follow by applying convexity at the midpoint of \(m+1/2,m+3/2\) and of \(m,m+1\), respectively. Thus on every odd grid it is at most 2 and differs from one by at most \(1/h\). The even ratio is one.

**G 44–51, N 55–66.** Write \(Q=\sum u_j=q_i+d\) for \(k\) nonconstant slots of weights \(u_j\in\{1/2,1\}\). The total excess index in the input is \(m-d\). The beta integral gives the Dirichlet–multinomial formula (1) there. In detail the product operator has prefactor
\[
 l^{2d}\frac{\Gamma(q_i)}{\Gamma(Q)}
 \prod_{\nu=0}^{d-1}(s-\epsilon(q_i+\nu))
\]
and integrates \(\exp(\rho s\sum Y_j\log Y_j)\prod V_j(sY_j)\). In the continuum \(Y=U\) is Dirichlet with parameters \(u_j\) and the polynomial factor is \(s^d\). In the grid \(Y_j=(N_j+u_j)/h\) with \(N\) conditionally multinomial of size \(m-d\) and probabilities \(U\). Missing products are zero. The identity follows since the sum of the rising factorial weights at input excess \(m-d\) is \((Q)_{m-d}/(m-d)!\). The entropy factor is essential, even in the two-odd product with \(d=0\). Its value at \(n=2\) is \(2^{-\rho\epsilon}\). Associativity applies to the entire normalized product at fixed mesh. Nested argument fractions multiply.

**G 55–61, N 68–94.** With \({\cal P}\) denoting the appropriate product, set
\[
 C=A-A_*P,\qquad R=K-\kappa{\cal P}(P,P).
\]
Use the map of N 74–84 on \((P,C,B,R)\). Reconstruct the ordinary inputs first, solve the eliminated center rows of §322, and in each width use the output center only for the term linear in that center. The \(R\) output subtracts the product of the two **input** odd centers. This convention cancels its leading derivative in \(P\). A simultaneous update subtracting the new centers would require different estimates. At odd \(n=1\) use the exact initial values instead of dividing by a zero divisor. Section 3 below gives a uniform version of the local analytic argument.

**G 63–72, N 96–112.** Conditional Taylor expansion must center on \(z_j=\mathbb E(Y_j\mid U)\), since generally \(z_j\ne U_j\). The factor \(1-t\) in the Taylor integral cancels the singularity at the end of the segment. The product prefactor error costs at most \(d(d+1)/h\) relatively, also for absent products, with ratios at \(s=0\) interpreted by continuation. For odd \(m\ge1\), the divisor to compare with \(G_-(s)/s\) is \(G/(s-\epsilon/2)\). The integral in G 69 is exact also at \(m=1\). The first prefactor \(s-\epsilon/2\) must be removed before estimating the product. Section 4 supplies numerical bounds for these steps.

**G 74–86, N 114–138.** Fixed-index analyticity follows by triangular induction after division. At odd \(n=1\), \(P=\exp[-s(\rho\log h+b)]\), \(A=c(z)P\). All other right sides use the same \(\epsilon=s/h\) in each child. The continuous center jets in \(s\) are \(1-\rho\psi(3/2)s\) and \(\kappa+(K_1-\kappa\rho\psi(2))s\). The odd width adds \(A_1s\) to \(A_*P\), including the factor two from the ratio of the leading gamma factors, and \(B=B_1s+O(s^2)\). The fixed-degree derivatives of the logarithms in §348 contain \(bm\) in odd degree and \(b(h-1)\) in even degree. Subtract the tilt \(h(\rho\log h+b)\) and the limiting derivatives. The duplication and recurrence formulas for \(\psi\) reduce the corrections to
\[
 E(h)=h(\psi(h+1)-\log h),\quad
 d^P=\rho E(h)-b/2,\quad d^A=A_*d^P+A_0-A_1/2,
 \quad d^K=\kappa(\rho E(h)-b)+K_0,\quad d^B=0.
\]
These agree with G 76–82, including \(m=0\). Log convexity gives \(0\le E(h)\le1\) for all \(h>0\), by the secants on \([h,h+1]\) and \([h+1,h+2]\). Thus \(|d_n|\le10\), using the values in [drift99.log](../computations/drift99.log) and \(1.34<A_*<1.35\). This derivation only needs the exact linear coefficients of the fixed-degree expansions. The corrected samples match the finite grid through first degree even after insertion in the divided map. Agreement in just the constant terms would give a larger residual and lose the asserted rate.

**G 90–103, N 140–178.** Independently, the critical cubic marginal in N (2) is exact at zero. The normalization sum for triples \(i+j+k=m-1\) is \(2m C_m\) and the sum on the two remaining indices is one. Thus the update for \(Z_m\) has factor \(1+3/(2m)\), with no additional mesh multiplier. Inserting the resulting product estimate in (2) gives the displayed sum with \(j^{-2}\) for the previously accumulated forcing. The direct contribution from step \(m\) after dividing by \(m+1\) is \(O(\epsilon(m W_{m-1}+\epsilon))\) and need not be \(O(r_m/m^2)\). More precisely the direct estimate is
\[
 \frac{p_m}{m+1}\le C p_0+C\sum_{1\le j<m}r_j/j^2+r_m/(m+1).
\]
For the specified \(r_j=C\epsilon j(\max_{i<j}p_i+\epsilon)\), bound the last term by \(C\epsilon m W_{m-1}+C\epsilon^2\) and absorb the first term into \(W_m\) on a smaller block. This repairs the intermediate inference at G 99 and N 165–172. A single forcing spike at \(j=m\) would disprove the shorter estimate for general forcing. Below we give an independent direct proof of the stated rate.

**G 104, N 180–186.** On any fixed positive compact annulus the one-new-slot argument is valid for the normalized equations. One may use successive dyadic intervals \([a,2a]\), treating all products with that interval as the unknown part as linear there, then subdivide to contract. This avoids taking infinitely many shrinking strips. In the dilation proof of analyticity (N 94), choose the small complex parameter disk successively for each of the finitely many dyadic intervals. The normalized operator coefficients depend analytically on the dilation because the simplex fractions remain real and the products are absolutely dominated. This gives bounded derivatives on the compact interval needed in N 98–105. On the grid the unknown slot can always be telescoped using the already controlled smaller inputs for its coefficient. The forcing then involves the continuous value at that slot. The strip coefficient tends to zero with strip width and mesh by §360, whereas the known errors have finite amplification on a fixed annulus. The same product estimate applies to the entire observable \(J\). Undoing the weights only on this annulus gives G 27–31.

## 2. Effective scalar estimates

Write \(G(\alpha,x)=\eta-c,\ D=G_x,\ z=-\sqrt{1-\epsilon}\) as in §§322–324. Avoid confusing \(\eta\) here with any norm parameter. The bounds
\[
 1<D_-<10,\quad G_+>1,\quad a_0=-D_-/(2G_{\alpha,-})\in(-1.3,-1.2)
\]
follow from the formulas and [critical98.py](../computations/critical98.py), [drift99.py](../computations/drift99.py). On the complex polydisks of radius \(10^{-4}\) about \((\alpha_c,\pm1)\) the formulas give \(|G|<100\), \(|c|<3,\ |g|>1/2,\ |k|<2,\ |\alpha|<1\). For instance \(|\chi-\chi_c|<.001,\ |r-r_c|<.0001\) by differentiation, \(|1-rx|>.97\), \(S,S'\) vary by less than .001 by the integral formula, and \(g>.65\) at the centers. The variation of \(k\) is below .002 by its explicit formula, with \(1<k<1.4\) at the centers. The denominator of \(c\) has modulus above 1.4. Thus the first and second partial derivatives of \(G\) within the half disks are bounded by \(10^7,10^{12}\) by Cauchy.

For \(|\epsilon|\le10^{-25}\), solve \(G(\alpha,z)=0\) on \(|\alpha-\alpha_c|<10^{-16}\). On its boundary the linear term \(G_{\alpha,-}(\alpha-\alpha_c)\) has magnitude above \(10^{-16}/3\) while the shift in \(x\) costs at most \(10^{-18}\), and the pure quadratic remainder in \(\alpha\) at most \(10^{-20}\). Rouché yields a unique simple analytic root. On \(|\epsilon|\le10^{-35}\), Cauchy gives
\[
 |\alpha(\epsilon)-\alpha_c-a_0\epsilon|\le2\cdot10^{34}|\epsilon|^2.
\]
Here the error is at most \(.2|\epsilon|\). Thus \(\epsilon < \lambda_c-4\alpha(\epsilon)<10\epsilon\) at each positive such \(\epsilon\). Reality follows from uniqueness and conjugation. The intermediate value theorem covers every positive gap up to \(10^{-35}\). The branch is the physical one since \(D>0\) on the real segment \([-1,0]\) by §324 (there \(g>0\) from the same scalar formula). This also proves \(|\alpha-\alpha_c|<3\epsilon\).

On \(|s|\le r=10^{-27}\) and at fixed \(h\ge1/2\), use \(\epsilon=s/h\). The delay \(x=(-1)^i(1-s/h)^h\) is within \(2|s|\) of its endpoint. For odd \(m\ge1\) divide \(G\) by \(s-\epsilon/2\) using the product of the integral in G 69 and the average of \(D\) from \(z\) to \(x\). The integral differs from one by at most \(10|s|\) by its binomial expansion and \(\sqrt{1-\epsilon}\) factor. The average differs from \(D_-\) by less than .001 by the bounds above. The even \(G\) differs from \(G_+\) by less than .001 as well. Both reciprocal multipliers thus have modulus below 2 on this disk, including the continuum. These estimates require no division at \(n=1\).

## 3. A common jet bound for all degrees

The following bounds are for the signed map \(T_s\) of N 74–84, with both the grid and limiting rules. Freeze the values at all inputs, including those nested in the reconstruction of \(K\), when varying the scalar \(s\). On
\[
 |P|\le2,\quad |C|,|B|,|R|\le1,\quad |s|\le r
\]
one has \(|A|<4,\ |K|<2\) since the two-odd tilt has modulus at most \(2^{2r}\). All components of \(T_s\) have modulus below \(10^{15}\). Here are majorants for this and subsequent uses.

* For a product of length \(k\) the entropy factor is bounded by \(k\), and the prefactor after the odd cancellation when needed by 6, since \(l^2<3\), \(\Gamma(q_i)/\Gamma(q_i+d)\le2\) and the remaining linear factors have modulus at most \(r\). The absolute sum for a center row is at most
\[
 12\sum_{k\ge2}10(k+4) k\,16^k/k! <10^{13}.
\]
Indeed \(|F_{j\ell}|\le10(k+4)/(j!\ell!)\), the slot bound is 4 and both parity and coordinate choices are included. The width and signed substitutions preserve the asserted \(10^{15}\) bound. At \(s=0\) only \(k=2,3\) occur in these sums and the entropy is one. The sum with \(k\) omitted as a multiplier is then below \(10^6\). The two signed widths vanish at zero. For \(R'\) only the \(k=2\) part and the subtracted pair remain.
* At the constant input \(H_0=(1,0,0,0)\), the derivative of \(T_0\) in the \(P\) row along \(P\) is exactly the sum over the three slots in the pure cubic probability average. This follows from \(Q_{3,-}=D_-W\), the triple prefactor \(2l^2\) after division, and associativity. The \(R\) row has only a \(C\) derivative, since \(Q_{2,+}=G_+\kappa\) and \(A=A_*P+C\). The two width derivatives vanish. Each remaining directional derivative on one coordinate in sup norm is bounded by \(10^6\) by Cauchy in a unit direction at \(H_0\). At \(n=1\) the prescribed initial row has no input derivative.
* When the inputs differ from \(H_0\) by at most \(10^3|s|\), the derivative differs from this leading operator in maximum norm by at most \(10^{47}|s|\) for \(|s|\le10^{-96}\). For the scalar change use Cauchy on \(|s|\le r\) with a further directional disk of radius \(1/4\) in the frozen values. For the variation of inputs use two directional disks of radius \(1/4\) and the bound \(10^{15}\). This reasoning bounds the entire multilinear averages as functions of the input arrays. It does not count the number of mesh points.

Let \(H(s)\) be the first jet in signed coordinates, separately for each fixed grid degree and the limiting profiles. The slopes have modulus below 100 from the formulas in §1, with the derivative of the two-odd entropy factor at zero bounded by \(2\log2\). The map preserves these jets. In the continuum this follows by inserting the boundary expansions in the divided map, whose coefficients are regular at zero. On the grid it follows by analytic triangularity, including the fixed first center. For both, the image of the jet differs from it by at most \(10^{70}|s|^2\) on \(|s|\le10^{-96}\), by the double zero and the bound \(2\cdot10^{15}\) on \(|s|\le r\).

Take component weights \(1,10^{-20},10^{-20},10^{-10}\), dividing the component differences by their weights and by \(|s|^2\). The ball of radius \(10^{91}\) about \(H\) lies within \(10^3|s|\) of \(H_0\) on this disk. Its leading pure cubic derivative in this norm costs at most \(3/5\). Indeed in the grid cubic let \(Y=(N_1+1/2)/h\) with \(m-1\) trials, and in the limiting cubic \(Y=U_1\). Then
\[
 \mathbb EY=1/3,\qquad
 \operatorname{Var}Y=\frac4{45}\frac{m-1}{h}\quad\text{on the grid},\qquad
 \operatorname{Var}U_1=4/45,
\]
by total variance. Hence \(3\mathbb EY^2\le3/5\). The other leading costs are bounded by \(3\cdot10^6\,10^{-10}\), and the derivative perturbation by \(10^{67}|s|\). Thus the map contracts by less than .61 and preserves the ball. In the continuum take the holomorphic fixed point, identified by §361 and local uniqueness. On the grid use induction, since every nonlinear input is at a strictly smaller index with argument \(sY_j\). This proves the common bound without requiring a numerical version of the tree estimates.

Reconstructing \(A,K\) gives the asserted modulus 3, and the ordinary tilted bounds follow from §1 and \(L(s)\le1\) on the real block. Positivity of each center follows directly. For \(J\) at the leading constant the normalized values are \([\xi]J^0/l\) and \([\xi^2]J^0/l^2\), each above .001 by §359. They coincide on the grid and in the limit at zero. At frozen inputs in the same polydisk the normalized observable on \(|s|\le r\) is bounded by \(6\cdot10^4\sum_{k\ge1}k(k+1)^2 16^k/k!<10^{17}\), using the product bounds with Taylor coefficient majorants \(10^4(k+1)^2/(j!\ell!)\) from §353 and the integral for \(S\). Its change from the leading value at real \(s\le10^{-100}\) is below \(10^{45}s\) by scalar Cauchy at frozen inputs and the directional bound in input values as above. This proves the asserted positive signs. The two remaining grid signs follow by induction from the hat and chord equations in §308.

## 4. Numerical consistency bound

Insert the corrected ordinary grid samples \(V^\star_n=V_i(s_n)+\epsilon d_n\) in the grid map, forming their signed inputs with the **grid** product. Their signed distance from \(H_0\) is at most \(10^3|s|\) for \(|s|\le10^{-97}\) by the jet ball and the bounds on \(d_n\). More explicitly the normalized continuum unsigned slopes are below 10, the jet remainder in signed coordinates costs at most \(10^{91}|s|^2\), and the reconstructed pair has entropy derivative bounded by \(2\log2\) at zero. Passing to the corrected samples adds at most \(20|s|\) per ordinary component. Recomputing the signed pair uses a probability average and the same entropy bound.

The signed residual on \(|s|\le10^{-97}\) has magnitude at most \(10^{32}/h\). The following details justify the uniform numerical constant.

1. For \(\Phi(y)=e^{\rho s\sum y_j\log y_j}\prod V_j(sy_j)\), use Cauchy on the continuum disk to bound the first two derivatives of each \(V_j(sy_j)\) with respect to \(y_j\) by 4 there. The gradient entries then cost at most \(10^3k4^k(1+|\log y_j|)\) and the second derivatives at most \(10^3k4^k/\sqrt{y_i y_j}\). Indeed \(\sqrt y|\log y|\le1\) and the diagonal entropy derivative costs \(2|s|/y\). Conditional on \(U\), the variance of \(Y_j\) is at most \(z_j/h\). Taylor from \(z\) to \(Y\), using coordinate lower bound \((1-t)z_j\) along the segment, costs \(10^3 k^3 4^k/h\). Taylor from \(U\) to \(z\) uses \(|z_j-U_j|\le 2k/h\) and the integrated log bound \(1+|\log U_j|\). Since \(\mathbb E|\log U_j|=\psi(Q)-\psi(u_j)\le 3k\), both contributions together with the sample corrections cost at most \(10^6 k^4 4^k/h\).
2. Include the prefactor error of §1. The scalar changes cost at most \(1/h\) for the inverse multipliers, \(c\), and \(F_{j\ell}\) in units of \(10(k+4)/(j!\ell!)\). To see this, \(|x-x_{\rm cont}|\le4|s|^2/h\) by the log expansion and \(|\alpha-\alpha_c|\le 10^9|s|/h\) by Schwarz's lemma. For the odd divided expression compare its mean of \(D\) on the segment \([z,x]\) to that on \([-1,-e^{-s}]\), with derivative bound \(10^{12}\). In G 69 the difference from the limiting integral is at most \(20|s|/h\) by \(|\log(1-u)+u|\le2|u|^2\) for \(|u|\le1/2\). These changes are absorbed by the stated \(1/h\) allowances, using the inverse bounds of §2 and Cauchy in the parameter polydisks for \(F\). The same holds for the \(J\) majorant.
3. For the \(P,K\) residuals compare in ordinary coordinates. In the \(R\) residual the grid product subtracted on both sides cancels identically. The \(C,B\) residuals use the computed center in their linear part, so also include its residual times the width multiplier. At \(n=1\) the direct initial bound suffices. A common majorant including these operations and \(J\) is
\[
 \frac{10^{15}}{h}\sum_{k\ge1}(k+1)^6\,16^k/k! <10^{32}/h.
\]
The sum follows by expanding the sixth power into falling factorials. The prefactor allows \(10^6\) from the expectation, \(10^4\) from the larger coefficient family, 6 for the normalized product and the bounded scalar multipliers and additions.

The signed residual, except for the separately evaluated observable \(J\), has a double zero at \(s=0\). Each child sees exactly the same complex mesh since \((sY_j)/(hY_j)=s/h\), and the corrected samples match every necessary jet. Thus on \(|s|\le10^{-100}\) the residual is at most
\[
 10^{227}|s|^2/h
\]
by the maximum modulus principle. The uncorrected \(J\) comparison at corrected inputs has at least a simple zero by equality at the origin, giving \(10^{130}|s|/h\).

## 5. A direct logarithmic comparison

This argument avoids the intermediate iteration estimate discussed under G 99. For real positive \(s=\epsilon h\le10^{-100}\) put
\[
 L_h=1+\log(2h),\quad a=10^{80},\quad
 q_h=L_h^{-1}+as,\qquad E_h=s^2 L_h e^{as}/h.
\]
Here \(q_h\) is a comparison weight, distinct from the parity exponent. We prove by induction that the discrepancies of the signed components from their corrected samples are bounded by \(10^{250} E_h\) times the respective weights
\[
 1,\qquad 10^{-20}q_h,\qquad 10^{-20}q_h,\qquad 10^{-10}q_h.
\]
For a child fraction \(y\), including a product of fractions in a nested input, 
\[
 E_{hy}/E_h=y(1+\log y/L_h)e^{-as(1-y)}\le y,\qquad
 E_{hy}q_{hy}\le y E_h q_h .
\]
All these factors are nonnegative because the smallest index is \(1/2\) in half-index units. For the leading pure cubic the first row thus costs at most
\[
 3\mathbb E\left[Y(1+\log Y/L_h)e^{-as(1-Y)}\right]
 \le 1-q_h/10 .
\]
Indeed for \(0\le u,v\le1\) one has \(1-(1-u)e^{-v}\ge(u+v/2)/2\). Use \(u=-\log Y/L_h,\ v=as(1-Y)\), and \(3\mathbb E[Y(1-Y)]\ge2/5\). This strict margin is valid even at \(m=1\).

The remaining leading terms in the first row cost at most \(3\cdot10^{-4} q_h\). The \(R\) row costs at most \(10^{-4}\) after division by its weight, and the leading width rows are zero. The derivative perturbation costs at most \(10^{47}s\) in the first row and \(10^{67}s/q_h\) in each other row. Since \(as\le q_h\), the first cost is below \(10^{-32}q_h\), the second below \(10^{-12}\). All derivative bounds apply along the segment joining the signed input arrays, since both stay within \(10^3s\) of \(H_0\). The residual after division by \(10^{250}E_h\) costs at most \(10^{-23}/L_h\) in the first row and \(10^{-3}/(q_h L_h)\le10^{-3}\) in any other weighted row. This closes the induction, including the initial point where only the prescribed value is used.

Reconstruction of \(A,K\) costs a factor below 10 by the same child bounds. With \(e^{as}<2\) we obtain (A). For the Jacobian, changing from corrected inputs to exact inputs costs at most \(10^{22}\) times the maximum ordinary input error through the current node, by the \(J\) majorant and directional Cauchy at the small inputs. Combining with §4 and \(n\le1/\epsilon\) proves the stated uncorrected bound.

The numerical constants cover only the initial block. They do not quantify the analytic continuation of the transforms or the compact annulus part of Theorem 85.
