# Evaluating the 21,000 cutoff

[Proof](../paper/Descent120.tex) · [Parameter checks](../computations/branch120.py) · [Spatial algorithm](../computations/nodes120.py) · [Descent](../computations/shoot120.py) · [Independent inequalities](../computations/realcheck120.py) · [Alternative blocking](../computations/recheck120.py)

## What is being evaluated

The calculation has three levels. The 385 parameter evaluations cover the entire mesh circle of Section 606 using conjugation. The spatial chart calculation reaches three of these nodes through degree 2001. The complete 18,550-step real descent uses one of those mesh values and the exact trial position, with an independent spatial truncation sufficient for the actual argument. It gives one scalar observation. None of these numbers is the stationary coefficient at index 225 or 226.

## 1. Identifying the nonlinear roots

The code in branch120 reuses [the earlier certificate](../computations/signs104.py) up to the end of the multiplier solve. The stored data are in the variable \(t\) defined by \(u=(1.005t)^2,\ -\epsilon=R_*u(2-u)\). Choose the small \(u=1-\sqrt{1+\epsilon/R_*}\). Either square root in the odd position is allowed because exchanging the sites of the cycle preserves the eigenvalues. On the negative real axis take the root using \(i\sqrt{-u}\) if needed. Each of the four validated series has polynomial norm below 20 and tail allowance below \(10^{-22}\). At the node \(|t|<.04\), charge \(20|t|^{20}\) in addition to that allowance after the first twenty slots. Only the initial identification uses this accuracy.

The rate equation is the first characteristic determinant, with \(\mu=\sqrt{1-\epsilon}\). For the cycle use the two equations at opposite width offsets \(a,-a\), with the even parameter \(k\) of signs104. The signs of the reflected derivatives are reversed only in the first column. The code inverts the Jacobian at the center. The enclosing rate root and cycle root are within \(10^{-18}\) and \(10^{-17}\) of the respective proposals by direct comparison with the coarse series. The corresponding preconditioned map has derivative norm below .1 in each box. For the matrix test the approximate inverse may be taken at the exact rate and the proposed center, enclosed by interval arithmetic. The inverse is fixed while the Jacobian ranges. Use complex modulus and the maximum over components. The straight segment to the selected root therefore yields error at most the preconditioned residual divided by .9. This proves the much smaller enclosures after the final residual tests. The number of Newton steps and the precision of intermediate proposals have no other role.

The slow multiplier is the root near one since the coarse \(|b-1/2|<.01\) and \(|h|<.001\) force \(|\exp(h/b)-1|<.01\), whereas the second candidate differs from one by more than one. The logarithm agrees with \(h/b\). In particular the quotient has the sign \(h/\log M_{\rm cyc}\). The regular scale is \(\ell_*=\sqrt{b/(hT_3)}\) with \(T_3\) unscaled. The selected root has positive real part on the disk by the earlier analytic scale bound. Replacing \(\epsilon\) by its conjugate takes the selected parameters to their conjugates. The programs check the branch directly at both real endpoints and treat the pure imaginary node exactly.

## 2. Checking the spatial solve

The scalar solver uses **unscaled mesh poles**. At nonzero mesh the raw pencil at power \(i\) is evaluated at \((-\sqrt{1-\epsilon})^i\). The raw spatial variable is divided by 64 so that the right side of the linear solve remains in a convenient range. All five convolutions use only positive-degree factors. The initial exponential constants \(e^{\pm\alpha}\), the quotient constant \(\sinh\alpha\) and the derivatives at the equilibrium are supplied separately. In order \(n\), let \(p_\pm\) be the two lower exponential contributions. Then the lower quotient coefficient is
\[
 f=(p_+-p_-)/2-[AF]_n^{+,+}.
\]
The first lower row is \((x-1)[AT]_n\) and the second is
\[
 (1-rx)\big((p_++p_-)/2+(2+\chi)f-[TF]_n^{+,+}\big)-4f.
\]
These are the two signed rows in Section 591. The derivative of the quotient in width excess is \(\alpha\cosh\alpha-\sinh\alpha\), and its center derivative is \(\alpha\sinh\alpha\). Storing these contributions after solving is essential.

The online block partition can be checked for an arbitrary ordered pair \((i,j)\) of positive indices with \(i+j\le L\). Let \(p=2^{\lfloor\log_2\min(i,j)\rfloor}\) and \(l=p\lfloor\max(i,j)/p\rfloor\). At step \(l+p\), exactly this pair of blocks is multiplied. Both have been solved, and \(l+p\le i+j\). If the indices are in the same block, the single ordinary product already contains all ordered pairs. Otherwise two products are used. No earlier or later block multiplication contains the pair. This handles the incomplete last block by discarding sums above \(L\). At each scale the total number of input slots is linear in \(L\), in addition to the cost of the polynomial multiplications.

The regular composition is finite in \(V=(s/S)^2\) and uses \(g=(1+S^2V/h)^{-b}\). A polynomial \(P=P_0+V^pP_1\) is composed by
\[
 P(Vg^2)=P_0(Vg^2)+V^p(g^2)^pP_1(Vg^2).
\]
The second product needs only the remaining precision after the shift. Each odd coefficient also uses one final multiplier \(g\). No convergence of the infinite binomial expansion at the weight is required for a finite substitution. Each output disk is in units \(S^n\), so summing the complex radii bounds the two-field weighted error. The actual moving-radius spatial argument is below \(1.187/\sqrt{21000}<.0082\). The numerical comparison uses that smaller cap. It does not supply the same precision at .023972.

The full-node runs used a requested 2250 decimal digits with 30 guard digits. At 1580 requested digits the real positive node gave a bound about \(6.59\cdot10^{-671}\) and node 145 about \(2.89\cdot10^{-541}\), both insufficient. At the higher precision all three sampled charts pass. [Direct checks](../computations/realcheck120.py) compare the block sums to literal coefficient sums and the binary substitution to direct finite binomial sums through degree 43 at five nodes. This exercises nonreal arithmetic, a repeated block, the diagonal, boundaries at powers of two and an incomplete final block.

## 3. Positive scalar calculation and branch identification

The saved center \(y\) is the 340-bit dyadic trial of [the confirmed trajectory](../computations/recover119.py). Evaluate its degree-62 polynomial at the exact mesh \(3/20000\). Its norm on \(2^{-12}\) is below two. The time equation and derivative used for the real comparison are
\[
 v-M-y-\sigma(\log U-hv)=0,\qquad
 U=(e^{hv}-1)/h,\qquad 1-\sigma/U.
\]
The root uses the ball of radius 32 about \(M=21000\). The error allowance of \(10^{-1250}\) follows from the residual and the derivative on that ball. For the actual \(s=U^{-1/2}<.00265\), the omitted spatial terms from 1032 to 2001 are bounded by the separate sum from Theorem 180, with factor \((.00265/.026)^{1032}\). The resulting component errors are below \(10^{-1000}\). This is a second evaluation at the positive mesh, at the much smaller spatial argument.

The real solver never trusts the step from scalar Newton alone. With \(C\) the current Jacobian, the signed right-hand matrix for the delayed variation is
\[
 -B=\begin{pmatrix}
 \chi-2-T_d & -1-A_d\\
 e^{-4\alpha}\partial_w f_+ & e^{-4\alpha}\partial_T f_+
 \end{pmatrix}.
\]
All computed centers are exact dyadics. The rate, hyperbolic tangent and exponential are enclosed for the true input. The two block Hessians cost less than \(10^4\) each on the .06 neighborhoods, by the integral formula of Section 597 with \(4e^{1.2}8<10^4\). After the inverse of norm below 100, the preconditioned Taylor remainder is smaller than \(10^{11}V^2\) and the corresponding Lipschitz constant below \(10^{11}V\). An interval in a proposed derivative can be used to bound the exact operator at the center. Matrix norms use the maximum of outward upper endpoints.

Within a block write the current error as \(Pz+f\) with \(z\) the error at the start of the block. The current equation gives \(U(Pz+f)+e\), \(\|e\|\le d=10^{-876}\) on the box. The local bound for the new \(f\) is \(\|U\|\|f\|+d\), or, for a pair following an older \(f_0\), \(\|UU_{\rm prev}\|\|f_0\|+(1+\|U\|)d\). Thus the test bounds the image of every allowed new current error, with all actual older inputs held fixed. It is below \(V/2\), and the Lipschitz bound proves a unique small correction. The same argument starts anew when the block resets. Resetting every eight steps without pairing residuals failed the guard at site 7359. Grouping pairs and retaining the signed product across 64 steps passes. The separate run with 128-step blocks and 948 decimal digits rechecks the printed endpoints with exact rational conversions. It uses the same starting chart and a tighter residual threshold.

For equal delayed inputs the first equation gives \(w=(2+\chi-G)/(2+\chi-T)\). On any interval between two candidate solutions in the box its numerator is positive, hence \(w\) stays between their widths. Differentiating the second equation along that curve gives the sign in Section 631 after removing the positive factor \(e^{\alpha T}/(2+\chi-T)\). The inequalities in [Scalar120](../lean/Scalar120.lean) and realcheck120 verify strict negativity. This identifies the constructed solution with the one in Section 627 by backward induction.

## 4. Infinite real germ at the same trial input

The theorem uses the analytic spatial equation with the selected rate and cycle normalization. The small-disk proof is independent of any analytic continuation of a stationary mesh series. For \(W=.00265\) and \(r_w=.00017\), put
\[
 D_*=\frac{1-2\log(1-r_w)}{1-2h},
 \qquad d_*=\frac{-2\log(1-r_w)+2h}{1-2h}.
\]
Then \(|D|\le D_*\), \(|D-1|\le d_*\), and
\[
 |w-1-h|\le(h+W^2)(d_*+D_*(e^{hD_*}-1))+W^2<h-.00014 .
\]
The shift fixed point is uniform on that disk, with derivative below .001. Hence \(|X(s)/s|^{2002}\le(1.00014)^{-1001}<.87\). The frame and critical rate bounds of Sections 625–626 are estimates at an arbitrary argument with \(|s|\le.024\), with the delayed argument \(X(s)\). They apply in the smaller disk independently of the site number. They give inverse below two and transfer below 1.002. The homotopy displacement in Section 633 therefore leaves strict room. Dividing by the vanishing power is justified by the pointwise estimate and removable singularity. The fixed point is the unique holomorphic continuation of the selected chart at this fixed mesh, and the real sequence of arguments satisfies the same shift law.

The numerical result concerns the spatial orbit at one prescribed positive mesh and position. The difference from the infinite germ is much smaller than the numerical enclosure. It does not follow that the 230 Taylor coefficients are known to the same accuracy or that the trial position solves the fold.
