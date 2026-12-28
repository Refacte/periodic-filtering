# Centered adverse energy and block boundaries

[Original proof](../paper/Restart130.tex) · [Earlier one-sided comparison](../paper/Lens129.tex) · [Reserve](../paper/RelativeAngle128.tex) · [New response](../paper/Response132.tex)

## Theorem 319

**Lines 4–15.** The frequency is \(k=m+1\), the sign reading is \(X_{k+1}\). In Section 776 the geometric term is restored to \(C_m\) before centering, so \(G_k=R_m+y_m\). The constant \(c\) on this parity is \(1+2K/b\) when \(k\) is odd and 1 otherwise, with \(K\) here the endpoint constant. Using the same \(c\) at both sites is essential. The physical lower enclosures at 270 and 271 give centered values greater than 16. The sign of \(y_{270}\) need not be inferred from an interval across zero. The actual order-272 result for the head uses the analytic gauge as well as the position.

**Lines 16–31.** For \(m=k-1\ge271\), the positive term \(c_j/(m)_j\) divided by its predecessor is \((m-j)(m-j-1)/(m(m-1))\). This decreases in \(j\) through 12. For \(j=12\) the cleared difference from \((m-20)/(m+4)\) has numerator \(36m+624\). Thus all ten terms have the right sign. For the first the excess over \(20/m\) after subtracting the required ratio is \((2m-88)/(m(m+4))>0\). Its previous value is \(c_1/(m-2)>577/(m-2)\) by the signed coefficient enclosures in adverse126. This gives the strict \(1/k^2\) lower bound with room to spare. Taking negative parts is order reversing and homogeneous under positive scaling. Hence \(c^2 e_k\le D_i(y)\le D_i(w)\). Absolute differences would give a false inference. For instance with zero outer and cut differences the reserve alone gives a strictly positive centered difference.

**Lines 32–42.** In estimating the two outer terms both exponential factors are bounded by the one at \(k-2\). The factor \(r_k\) is less than one. At \(N\) the logarithm of the displayed price times \(N^2\) is at most
\[
 \log(2/b)+2s+3\log N-.99d n_*<0 .
\]
The quoted bounds on \(sN\), \(b\), and \(\log N\) imply the strict sign. The derivative of \(3\log k-sk\) is negative thereafter. The jump *difference* is nonnegative by Theorem 304. The two predecessor coefficients are covered even at \(k=N\). This proves vanishing of the negative part. Neither the jump nor the whole difference must vanish.

## Theorem 320

**Lines 45–64.** The reference equals the physical series strictly below the block. The terms of its truncated polynomial vanish in the block, so the correction gives \(G_k\) there. One must retain \(G_{K-2},G_{K-1}\) separately. For example, starting artificially from zero would charge nothing on a transition from 10 to 0, although the true debit is \(100r_K^2/(1-r_K^2)\). The analytic construction of the reference and the proof that a given collection of intervals actually contains it are separate tasks. The criterion does not use the open derivative bounds of Theorem 314.

**Lines 65–81.** There are exactly \(K/2\) entries of each parity. The product denominator differs from the numerator by 24, so twelve factors survive at each end. For \(v=a-21+2i\), the factor after multiplying by 2 is \(1+v/(2K+v)>0\). The inequality \(v/(2K+v)\le v/(2K)\) holds for either sign, with difference \(-v^2/(2K(2K+v))\). The sum of the twelve \(v\)'s is \(12(a-10)<0\). Thus even though a few individual factors exceed one half the whole product is strictly below \(2^{-12}\). The limit is taken with parity fixed. At a truncated last block it is the *full* product that gives this bound. Inserting the actual zero-cost steps is justified by 319. The prefix product may greatly exceed \(2^{-12}\).

**Lines 83–99.** Theorem 311's first inequality works for an incoming value of either sign. With \(B^2=(1+\rho)/2\) and \(E=(1-\rho)/2\), both identities in Section 857 expand exactly. The right sides before squaring are \(B(1-P)>0\) and \(1-pB>0\). The induction begins strictly above \(-B\) and the propagated coefficient is strictly positive, so the critical case \(p=B\) causes no equality at \(-1\). Replacing the strict incoming inequality by a weak one could lose this property.

**Lines 100–end.** For an allowed cost \(E'>E\), the extremal affine step uses variance times the remaining product and a common scale, independently of the incoming sign. A prefix at distance \(O(1)\) from \(K B^{-1/12}\) is internal for all sufficiently large \(K\) and has product tending to \(B\). The incoming values converge to the fixed point of the limiting affine map since the contraction ratios are all at most \(\rho<1\). At that prefix the limiting outgoing value is \(-\sqrt{E'/E}\), strictly below \(-1\). After a finite failure set the next same-parity value to zero at no cost. On the other parity one may follow the zero-innovation recursion from the actual positive anchor, rather than assuming the unknown costs of that parity are already admissible. This recursion decays as \(O(k^{-12})\) by telescoping. Restore **both** original parities at a common sufficiently late fresh block. Each first original value is \(O(k^{-1})\) after centering, so its restoration price is \(O(k^{-1})\), since the inverse variance is \(O(k)\). All later costs vanish by 319. The changes are finite and affect the normalized primitive coefficient by \(c\,\Delta z_k/k\). This repairs the possible ambiguity about the second parity. The comparison fixes the head through 271. Any longer finite head that itself satisfies the same budgets works by starting the attack at a later block. There is no claim that the perturbation solves a fold equation.

## An exact finite alternative

For a prescribed horizon one can keep the exact product and both incoming values. On one parity let \(P_i\) denote the product of block \(i\), \(u_i\) the entire product before that block, and \(d_0=0\), \(d_{i+1}=P_i d_i+\sqrt{1-P_i^2}\). For a prefix of product \(p\) in block \(i\), the smallest achievable endpoint at uniform budget \(E\) is
\[
 p u_i z_\mathrm{start}-\sqrt E\bigl(p d_i+\sqrt{1-p^2}\bigr).
\]
Iterate the exact extremizers in 311, including the prescribed final prefix. Thus for a positive start the first failure threshold over a finite horizon is the minimum over both parities and nonempty prefixes of
\[
 \left(\frac{1+p u_i z_\mathrm{start}}{p d_i+\sqrt{1-p^2}}\right)^2 .
\]
It is attained and strictly above \(4095/8192\) for each finite horizon. The threshold decreases weakly to that number. This explains why sharpness in the infinite comparison does not give a finite sharpness statement or a physical bound.
