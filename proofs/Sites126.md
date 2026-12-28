# Fixed-site sensitivity at order 251

This sharpens the simpler 419-site construction in [the observation review](ObservReview126.md). The arithmetic checks are in [sites126.py](../computations/sites126.py) and [its transcript](../computations/sites126.log). We use Sections 638–643, 648, 650, 692 and 707 under their analytic and numerical hypotheses. The radius called \(R\) below is the smaller radius called \(r\) in Section 639.

## Result

Let \(R=2^{-12}\), \(\rho=6381510/10^{12}\), \(r_L=.00015\), \(T=R/\rho\), \(d=r_L/R=.6144\). The small sites are \(\rho e^{2\pi i k/429}\). The four large sites are \(r_L\) times \(1,-1,e^{i\pi/8},e^{-i\pi/8}\). Use the stripped output \(H=h_e(Y-y)/2\) of Section 650, with all other contributions to the signed readout fixed. Require the cap \(2\cdot10^{-55}\) for \(H\) on the disk of radius \(R\), and fix the Taylor coefficients through degree 249.

* **Lower bound.** In Theorem 239's analytic residual model the first raw fold row alone allows opposite shifts of \(X_{251}\) each exceeding 40.15, with the entire unperturbed finite solution preserved at the four large sites and 423 small sites. Omit exactly \(k=\pm35,\pm108,\pm178\) modulo 429. The retained set includes all four narrow repeats and their reflections.
* **Upper bound.** For any two such capped analytic outputs agreeing at the four large sites and any 424 small sites, the absolute difference of the two \(X_{251}\) is less than 8.353. If the 424 include the positive real site and the outputs are real under reflection, this improves to less than .219.

Thus 423 is maximal for the *existence* of such a large ambiguity under these hypotheses. The retained set for the lower bound is chosen. We compare to the exact unperturbed solutions at those sites. The construction does not duplicate a fixed machine algorithm, determine the true central readout, or give a physical counterexample to onset at 230. The upper bound assumes equality of the sampled values. Uncertainty for inexact measurements requires a further estimate.

## The forcing

Write \(w=\epsilon/\rho,\ v=\epsilon/r_L,\ c=\cos(\pi/8)\), and set
\[
 P(w)=\frac{1-w^{429}}{\prod_{j\in\{35,108,178\}}
 (1-2w\cos(2\pi j/429)+w^2)},\qquad
 L(v)=(1-v^2)(1-2cv+v^2).
\]
These are real polynomials with constant term 1 and degrees 423 and 4 respectively. The apparent poles of \(P\) cancel exactly by the distinct-root factorization. Add to the first raw fold row either sign of
\[
 E(\epsilon)=\frac{10^{-1120}}{81}\,
 w^{250}\frac{P(w)}{P(w/T^2)}\frac{L(v)}{L(d^2v)} .
\]
All true poles are outside the closed \(R\)-disk. Each factor \((1-\alpha w)/(1-\alpha w/T^2)\) with \(|\alpha|=1\) has modulus \(T\) on its outer boundary, where \(|w|=T\). The corresponding factor for \(v\) has modulus \(d^{-1}\). Hence
\[
 \sup_{|\epsilon|\le R}|E|=10^{-1120}T^{673}d^{-4}/81
 <1.277\cdot10^{-56}.
\]

For the small circle let \(f(\theta)=e^{-423i\theta/2}P(e^{i\theta})\). The checker uses the formal quadratic division recurrence starting with \(1-w^{429}\). With \(p_k=[w^k]P\), it bounds \(\sum_k(k-423/2)^2|p_k|<1382714\), hence also \(\|f''\|_\infty\). The sample maximum of \(|f|\) on \(j\pi/16384,\ 0\le j\le16384\), is below 71.539. These nodes avoid all six canceled roots since 429 is odd and coprime to 32768. The checker evaluates the quotient in absolute value with numerator \(2|\sin(429\theta/2)|\) and the three denominator factors \(2|\cos\theta-\cos(2\pi j/429)|\). Reflection covers the other semicircle. At a true maximum of \(|f|\), project onto the direction of \(f\) there. The projected first derivative vanishes, so Taylor's inequality to the nearest sample adds at most \(1382714(\pi/32768)^2/2\) to the actual grid maximum. Using the unrounded enclosure gives \(\max_{|w|=1}|P(w)|<71.546\).

On this circle take \(x=1/(dT)\) and \(y=d/T\). Inverting the quotient defining \(P\) bounds \(1/|P(w/T^2)|\) by \((1+T^{-2})^6/(1-T^{-858})\). For \(L\) use forward and reverse triangles separately. The check, again with unrounded bounds, gives
\[
 \frac{81|E|}{10^{-1120}}\le
 \|P\|_{\infty,1}\frac{(1+T^{-2})^6}{1-T^{-858}}
 \frac{(1+x^2)(1+2cx+x^2)}{(1-y^2)(1-2cy-y^2)}
 <80.177 .
\]
This is strictly inside the raw fold allowance.

## Existence and the common disk cap

The forcing is independent of the unknowns. Section 641 gives unchanged contraction and an extra initial step below \(1.5\cdot10^{10}(1.277\cdot10^{-56})\), leaving the ball of radius \(10^{-36}\) invariant. The unique perturbed solutions there are real under reflection and analytic in the mesh. At each specified zero their equations agree with the unperturbed system.

To recover enough slack for the cap, apply Parseval separately to each scalar component of \(\mathcal L(0)\) on the circle of radius \(2R\), where the bound is \(10^6\) by Section 643. Cauchy–Schwarz bounds its tail from degree 230 on \(R\) by \(t=10^6(\sum_{k\ge230}4^{-k})^{1/2}=10^6\,2^{-229}/\sqrt3\). There is no sum over components. The remaining allowances of Sections 643 and 650 give \(O=4\cdot10^{-66}+t+10^{-69}\) for ordinary and fold rows and \(J_*=4\cdot10^{-66}+t+10^{-60}\) for the terminal row. Consequently Section 641 bounds the unperturbed output by
\[
 (77000000+4.008)O+88008 J_*<1.40\cdot10^{-55}.
\]

For the difference, use the averaged derivative \(D\) on the segment of the two roots and the polynomial inverse \(B\) of Section 641. Write \(DB=I+U,\ \|U\|<10^{-9}\). The projected stripped row of \(B\) costs at most \(77000000+88000+4.008\), including the general terminal bound on the full disk. Its discarded tail costs at most \(.501(1.4\cdot10^{10})2^{-229}\). Thus the full stripped row costs below 78000000. The contribution of \((I+U)^{-1}-I\) after that row is bounded by \(78000000/(10^9-1)\) per unit input. Together with the tail this is below .08. Only the direct first fold column, bounded by 4.008, remains. This uses the reasoning of Section 692 without importing its small-circle terminal estimate. Hence the perturbed output is below \(1.40\cdot10^{-55}+4.1(1.277\cdot10^{-56})<2\cdot10^{-55}\).

## Readout and converse

The first nonzero change in the equations is at degree 250, with opposite coefficients \(10^{-1120}/(81\rho^{250})\) in magnitude. Invertibility at zero gives identical jets through 249 and the constant inverse response at 250. Theorem 239 gives a stripped first fold response of magnitude greater than 3.938. In the notation of that theorem put
\[
 C=\frac{(2\pi^2)^{250}}{247!\,226\cdot227\,b}.
\]
The two shifts thus have opposite signs and each has absolute value greater than \(3.938\,C\,10^{-1120}/(81\rho^{250})>40.15\).

For any two outputs agreeing at the specified sites and in their lower jets, put \(z=\epsilon/R\). Divide the difference by \(z^{250}\) and a factor \((z-a)/(1-\bar a z)\) for each common sample site \(a\) in this coordinate. All singularities inside the disk are removable. The quotient is bounded by \(4\cdot10^{-55}\) by the maximum principle, using radii tending to one if necessary. At zero the removed finite product apart from \(z^{250}\) has modulus \(T^{-m}d^4\) for \(m\) distinct small sites. The resulting diameter bound is
\[
 4\cdot10^{-55} C R^{-250}T^{-m}d^4.
\]
At \(m=424\) this is below 8.353. At \(m=425\) it is below .219. If the positive real site occurs among 424 common small sites, reflection supplies at least one more since the remaining 423 form an odd number of nonreal points. This last inference needs reflection and the specified real site, or another reason the common set grows under conjugation.
