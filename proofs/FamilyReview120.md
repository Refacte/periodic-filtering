# Terminal signs at both parities

[Reviewed statements](../paper/Far119.tex) · [Earlier analytic notes](Terminal119.md) · [New classification](../paper/Odd120.tex) · [Checker](../computations/familycheck120.py) · [All exceptional intervals](../computations/familycheck120.log)

The line references below count the original unmodified source. I find no counterexample to Theorems 185–188 under the inherited assumptions. Two logical details are important. Freeze the selected scalar when applying 185 to a whole interval box. Keep the moving tube bound separate from the scalar chart comparison, including when the comparison circle is enlarged again. The principal new result classifies every failure at odd sites and finds the unique smallest absolute normalized coefficient in both parities. These are state coefficients at individual sites. No claim about the sign of the stationary readouts follows directly.

## 1. Theorem 185

**Far119 lines 263–278 and Triangular119 lines 6–35.** At each positive slot the two inequalities on the endpoints give
\[
 (1-a_i)l_i\le b_i(x)\le(1-a_i)u_i.
\]
Indeed the induction on strictly earlier indices permits the substitution \(z=x\). The equation for the actual slot and \(1-a_i>0\) finish the proof. This argument needs no slope lower bound or monotonicity of the operator. If \(N=0\) the initial hypothesis suffices. At \(a_i=1\) the result could fail, for example with \(b_i=0\), a zero interval and a nonzero fixed value. The Lean statement has the same quantifiers.

In line 278 the application uses a scalar derivative depending on \(V_0\). For each fixed parameter and choice of chart inputs first fix the exact scalar \(V_0\) in its proved interval. Define \(a_i\) at that constant, and define \(b_i(z)\) by using this same constant, \(z_1,\ldots,z_{i-1}\) and slot \(i\) equal to zero. Thus \(b_i\) ignores \(z_0\). The derivative used for the endpoints is then fixed even as the theorem quantifies over arbitrary \(z_0\). Every test vector is in the whole box, including at endpoints of the earlier intervals. Whole-image inclusion proves both endpoint inequalities. Treating \(a_i\) as fixed while varying the scalar independently in \(b_i\) would require an additional argument.

## 2. Theorem 186

**Far119 lines 280–307, Terminal119 lines 7–21.** The sign in \(t=m\epsilon/(2\pi)\) is positive. The physical state \(X_m\) here is in width excess and center coordinates. In Section 617 the symbol is reused for a framed error. At the site radius \(a_m\), the uniform moving-frame bound costs a factor three in physical coordinates. For its coefficient at order \(k\), changing scale costs \((2\pi/(ma_m))^k\), largest at 229. The factor \(\sqrt m\) is used for \(Z\) only. Since \(W_m\) is a constant times \(m^{-320}\), the normalized bound decreases as \(m^{-319.5}\). The omission of the absolute factor three or using the larger scalar radius directly for the infinite trajectory would be unjustified.

**Far119 lines 309–314, Terminal119 lines 25–40.** With \(u_{\rm time}=vE(hv)\) the time logarithm is \(\log(vE(-hv))\). Branches of \(E\), its logarithm and its inverse square root come from zero. For \(|z|\le5.04\) there is no nonzero \(2\pi i\) multiple. Outside \(|\Re z|\le1\), use \(|e^z-1|\ge1-e^{-1}\). In the strip factor \(E(z)=e^{z/2}\sinh(z/2)/(z/2)\). The squared modulus of \(\sinh(x+iy)\) is \(\sinh^2 x+\sin^2 y\), giving the claimed reciprocal bound via \(\sin y/y\) decreasing on \([0,2.52]\). At radius one, \(\|E(-z)-1\|\le \mathrm e-2\). The radial logarithmic derivative is \((1/E(z)-1)/z\), which gives the bound 16 after integration. In differentiating the full time map, the contribution \(-1/V\) in the derivative of \(\log E(-z)\) cancels \(1/V\) from \(\log V\). Thus the derivative is \(\sigma/(mVE(z))\). The claimed .005 ball and .002 gain close even at 13100. Uniform scalar iteration on this disk constructs a holomorphic branch. The constant and invertible positive-order equations identify the finite jets with those of the selected time at the smaller radius.

**Far119 lines 319–328, Terminal119 lines 44–66.** Both input positions are uniformly bounded on \(5/m\le2^{-11}\). At 21000 also \(5/m<2^{-12}\). Use the sigma bound on .01 from [gauge117](../computations/gauge117.log) and pay the full Taylor tail from order 63. The displacement \(\Delta_m\) is a bound on \(v\), so the division by \(m\) of the equation for \(V\) cancels. The logarithm factor below 27 is used at the two sites and at the left endpoint only. Its product with \(m^{-63}\) decreases. The formula \(ds/dv=-s e^{hv}/(2u_{\rm time})\) gives both derivative bounds on the entire line segment in the time ball. For the retained chart the maximum of \(n(25/26)^{n-1}/.026\) occurs at \(n=25,26\), giving a derivative bound below 376. The Cauchy estimate from .026 alone would not give 500. The .034 bound at the larger stationary radius in [larger119](../computations/larger119.py) gives an alternative. The analytic omission in Section 614 keeps the \(|s|/.040\) factor for the mesh tail, as needed after multiplication by \(\sqrt m\). Dropping it at a single site in [recover119](../computations/recover119.py) is conservative. Every term of the retained spatial chart has positive spatial degree, a fact checked again for both inputs in the new program.

**Far119 line 330, Terminal119 line 72, recover119 lines 9–60.** The retained mesh slots in the inherited chart are scaled at \(2^{-16}\) and the proposed position at \(2^{-18}\). The loader identifies both data files by decompressed content and the proposal uses the 340-bit midpoint of the trajectory at site zero. The extra slot in \(mh\) is necessary since its formal valuation is one. The unspecified slot of \(V\) at degree 230 cannot enter the numerator through degree 230. Division by the shifted denominator is lawful since the constant \(2\pi\) is nonzero. For \(U=VE(z)\) the derivative of the residual in \(V\) is \(1-\bar\sigma/(mU)\). The contraction gives a scalar error below \(10^{-305}/.998\), so the initial ball contains the exact scalar. Starting from this exact constant in the interval extension, eight Newton substitutions kill all errors through 229. Overlap of the residual with zero alone would give insufficient evidence.

**Recover119 lines 61–108, overlap119 lines 6–20.** The program charges time, spatial omission, mesh omission and the independent tube before printing. The four rounded pairs in lines 295–298 of the paper fit the printed tolerances. The two methods share chart data, and the overlap test is a diagnostic. As a separate test of printed decimal endpoints, I regenerated each computed ball \(w\) including the four error charges, interpreted the printed center \(p\) and radius \(r\) as exact rationals, and compared them with the dyadic midpoint and dyadic radius by exact rational arithmetic. In every case
\[
 |p-\operatorname{mid}(w)|+\operatorname{rad}(w)<.9998\,r.
\]
This also excludes a possible tiny outward expansion when the printed string is read back into Arb. From [recover119](../computations/recover119.py) use its exact steps through line 96. The two exact dyadics are returned by w.mid().fmpq() and w.rad().fmpq(). The decimal strings can be passed directly to fractions.Fraction. Minimum relative slack at the two sites exceeded .000234 and .000531 respectively.

## 3. Theorem 187

**Far119 lines 337–352, family119 lines 3–42.** The signs for \(k=0\) and positive \(k\equiv0\bmod4\) differ. The supplied sign test handles this. Set \(q=1/m\). The expansion \(e=\sum_{i=1}^{229}(2\pi q)^{i-1}t^i/i\) is \(mh/(2\pi)\). With constant zero, composition of the kernels initially computed at 1650 bits requires exactly the first 230 slots. In particular \(L(eV)=\log E(-mhV)\). The interval for \(-q\log q\) follows from monotonicity on \([0,1/13100]\) with the continuous left endpoint. Dependence among \(q,\sqrt q,-q\log q\) may be lost in interval evaluation, which enlarges the image. The displayed map is enclosed for every fixed choice. At the scalar slot the image is invariant and contained inside the proven contraction ball. At every other slot only \(\log V\) can contain the current coefficient since \(e\) has zero constant term. The slope equals \(q\bar\sigma(0)/V_0\). Part 1 justifies applying the triangular lemma with this fixed slope.

**Family119 lines 43–73.** The stored spatial coefficient at index zero is exactly zero in both components. Horner evaluation starting at the highest slot and stopping at index one produces the chart with its first spatial power divided out. Multiplication by \(V^{-1/2}D(eV)\) reinstates that power in normalized units. For odd sites one must use the negative argument in the remaining powers. This form is regular at \(q=0\). The child intervals meet at exact common endpoints in the dyadic coordinate. Each accepted box has passed whole-image inclusion. On failure the routine returns false and the caller subdivides, and the negative control in [overlap119](../computations/overlap119.py) exercises that return. The cap on subdivisions is a failure guard. The cover on record closes after eight intervals.

**Far119 lines 354–358, family119 lines 74–100.** For the uniform error the mesh-tail term of the physical chart carries at least one power of the spatial argument. This cancels the growth of \(\sqrt m\) at the infinite endpoint. The derivative bound in normalized units gives \(500\cdot.15=75\). The omitted uniform charge is below \(10^{-11}\), leaving the claimed margin. The three printed odd-site intervals clear their strict thresholds by more than this charge. The assertions in lines 98–99 by themselves have no explicit additional debit, so retain the printed intervals for these stronger numerical thresholds. The new classification below resolves both changes and every other exceptional coefficient.

## 4. Theorem 188

**Far119 lines 363–384.** The two first spatial coefficients at zero are positive, also checked by the chart inputs. At fixed order through 229 the normalized moving error tends to zero. On a smaller \(t\) circle, \(V\) tends uniformly to one, \(mh\) tends to \(2\pi t\), and the higher spatial powers at either parity vanish after normalization. The chart used in this passage has exact mesh inputs. No convergence of the original infinite formal series is assumed. At \(t=ix\) the factorization in line 379 uses the branch at zero. Putting \(H=1-u\cot u\), direct differentiation gives \(uH'=u^2-H+H^2\). Its coefficients obey
\[
 (2j+1)[u^{2j}]H={\bf1}_{j=1}+[u^{2j}]H^2.
\]
Every positive even slot is strictly positive. The positive even coefficients of \((1-H)^{1/2}\) are strictly negative and those of \((1-H)^{-1/2}\) strictly positive. At degree \(2j\) multiplication by \(i^{2j}=(-1)^j\) gives the stated sign, and the imaginary term uses \(i^{2j+1}=i(-1)^j\). This proves every kernel sign. It does not extend the physical coefficient cutoff.

## 5. An effective classification for all odd sites

[Theorem 190](../paper/Odd120.tex) uses the hypotheses of 186–187. In [familycheck120](../computations/familycheck120.py) lines 125–143 check both inherited input norms, zero spatial constants, and the six closed odd boxes for \(0\le u=\sqrt{M/m}\le3/32\) with \(M=13100\). The lower bound \(5\cdot10^{-5}\) on the retained oriented quantities here gives \(4.99\cdot10^{-5}\) after the error of Section 614. This covers every odd \(m\ge1490489\). Below it, obtaining sharp transitions requires care. A single ordinary rectangular interval evaluation loses too much information near a change of sign. The classification uses the following doubled control, first of a smooth approximation and then of its physical error at integer sites.

### 5.1 Interpolate a retained analytic family only

Set \(x=(64u-35)/29\), so \(u\) ranges from \(3/32\) to one. On the Bernstein ellipse of parameter \(r=1.8\), the image of \(x=(w+w^{-1})/2\) with \(|w|=r\), the real part of \(u\) exceeds .013 and its modulus is below 1.081. The same bounds hold in the interior. Put
\[
 q=u^2/M,\qquad \epsilon=2\pi qt,\qquad z=hV/q,\qquad h=-\log(1-\epsilon).
\]
Use \(\log M-2\log u\) for the continued \(\log m\), with \(\log u\) on the right half-plane. Its modulus is below \(\log M-2\log(.013)+\pi<22\). For \(|t|\le5.4/(2\pi)\), \(|\epsilon|\le5.4|q|<2^{-11}\). With \(|V-1|\le.009\) the bound
\[
 |z|\le 5.4(1.009)/(1-5.4|q|)<5.46
\]
gives \(|1/E(z)|<12\) from the same two-strip argument as in Part 2. Integrating the logarithmic derivative gives \(-\log(3-\mathrm e)+13\log(5.46)<24\). The map with the retained inputs \(y,\bar\sigma\) sends this ball into itself since
\[
 |q|\bigl[3+2(22-\log(.991)+24)\bigr]<.009,
 \qquad 24|q|/.991<.003.
\]
Hence the fixed point is jointly holomorphic, by uniform iteration, on a neighborhood of the closed product. The retained odd spatial argument is
\[
 s=-\frac{u}{\sqrt M} V^{-1/2} E(z)^{-1/2},
 \qquad |s|\le\sqrt{12|q|/.991}<.034.
\]
The branches are selected at \(t=0\) and by the time ball at one, and the nonvanishing of \(E\) on the \(z\) disk. The retained chart has absolute norm below one on the .034 spatial circle and \(2^{-11}\) mesh disk. The crude normalization by \(-\sqrt M/u\) costs under 10000. For the sum over omitted Chebyshev modes we use a tighter bound. The zero spatial constant supplies the factor \(|s|/.034\), so the normalized chart costs at most \(\sqrt{12/.991}/.034<110\). Define \(H=(2\pi/5.4)^{229}\). Cauchy's estimate gives an ellipse bound \(110H\) on each oriented coefficient, for all 460 rows. The physical orbit itself is never continued in \(u\).

For \(N=160\), put \(\theta_i=(2i+1)\pi/(2N)\), \(0\le i<N\). Lines 13–40 use the same whole-image test as 187 at \(u_i=(35+29\cos\theta_i)/64\), with a tighter candidate box. The slot signs are oriented first, and all 460 resulting intervals per node have radius below \(10^{-28}\). The values refer to the retained polynomials and the selected time for those inputs. Lines 42–49 compute the Chebyshev coefficients as
\[
 c_j=\frac{2-{\bf1}_{j=0}}N\sum_{i=0}^{N-1} f(\cos\theta_i)\cos(j\theta_i).
\]
The pairwise discrete orthogonality follows by summing the cosine product as two finite geometric sums. The sum for each frequency from 1 to \(2N-1\) vanishes in real part. Thus these coefficients interpolate the rows. The sampled cosine table is periodic modulo \(4N\) in the numerator with denominator \(2N\). The Arb matrix product carries the nodal rounding and transform errors through the computation.

For each row the substitution \(x=(w+w^{-1})/2\) yields a Laurent series symmetric under inversion. Its positive-order coefficient of \(w^j\) is half the degree-\(j\) Chebyshev coefficient. The latter has modulus bounded by \(2\cdot110H r^{-j}\) for \(j>0\). At the \(N\) nodes the mode \(T_{2N+j}\) equals \(-T_j\), and \(T_N\) vanishes. Thus any omitted mode has an interpolant of uniform norm at most one. Absolute convergence justifies summing the residuals, which proves an interpolation error at most \(4\cdot110H r^{-N}/(1-r^{-1})\). Since \(110r<10000\) this is bounded by the larger \(4\cdot10000H r^{-N}/(r-1)<10^{-21}\) used in the code.

### 5.2 Uniform physical error for \(m\ge M\)

At real sites use the same larger \(|t|\) disk with \(q=1/m\). Both positions and both sigma inputs satisfy the norm bounds of the preceding part. The time map estimate applies since the product \(m^{-1}(\log m+C)\) decreases. The uniform bound 22 for \(\log m\) alone is not needed on this unbounded range. Now \(|s|\le.0305\sqrt{M/m}\) and
\[
 \sqrt m |ds/dv|\le\sqrt{12/.991}\,\frac{12 e^{5.46}}{2(.991)M}<.4.
\]
The entire line segment joining the two time arguments satisfies these estimates. The retained chart derivative on .0305 costs below 500 by Cauchy from .034. With \(\rho=5.4/M\), the quantity \(\Delta_m\) in Section 614 is bounded here by
\[
 \Delta=\frac{10^{-36}+68(100\rho)^{63}/(1-100\rho)}{.997}
\]
because \(m^{-63}(\log m-\log(.991)+24)\) decreases and its logarithmic factor at \(M\) is below 34. Thus the normalized cost of changing time in the retained polynomial is at most \(200\Delta\). The normalized spatial omission is at most
\[
 D=\frac{.207\sqrt M}{1-\rho/.007}
 \left[(.0305/.040)^{270}+(\rho/.007)^{63}\right].
\]
Indeed the first term retains \(u^{270}\) before normalization, and the second term at least \(u\), explicit because every spatial term starts at positive degree. The factor \(H\) applies to these two scalar comparison errors only. The independent tube error uses the original small radius as in Section 613. Lines 51–79 bound \(H(D+200\Delta)\), plus tube and interpolation, by \(10^{-15}\). The numerical interval errors in the interpolating polynomial are still accounted for directly.

### 5.3 Exhaustive integer classification

In lines 80–123 a row of polynomial coefficients \(c_j\) has global derivative bound \(d=\sum j^2|c_j|\), since \(T'_j(\cos\theta)=j\sin(j\theta)/\sin\theta\) and \(|\sin(j\theta)|\le j|\sin\theta|\), including the limiting endpoint estimate. Tiny discarded coefficients are additionally charged in absolute value. For any inclusive block of odd sites, \(x(m)\) decreases and the two endpoint images give the exact midpoint and half-width of the containing real interval. Evaluate the retained polynomial at that midpoint by the three-term recurrence for \(T_j\). The interval evaluation covers all arithmetic errors. Add the half-width times \(d\), the discarded sum, and \(10^{-15}\). A row is removed from this block only if its entire range clears the required positive or negative margin. Unresolved rows pass to both disjoint children, partitioning the odd integers. An unresolved singleton causes failure. The original root block runs from 13101 to 1490487 inclusive. The first site of the separate tail argument is 1490489, so nothing is skipped.

Every row clears \(1.40\cdot10^{-11}\) in absolute value except the explicitly tested singleton \(m=657869\), row \(446=230+216\). That oriented singleton lies in \((1.368,1.370)\cdot10^{-11}\). The even-site lower bound at slot zero follows from the zero-slot test in family119 and the same error charge. This proves uniqueness across both components and both parities. The special location is a predicted witness only. Every other input is tested against the larger bound, so a wrong witness would fail.

In lines 144–163 the adjacent adverse blocks are merged within rows. The computed result is exactly one inclusive odd interval for each even center degree from 136 to 228. Their common intersection contains 13,014 odd sites. Their union contains 382,069 odd sites. For a fixed site the left-endpoint test cuts out a contiguous interval in the even degree index by strict decrease followed by strict increase. The right-endpoint test selects a terminal segment by strict increase. Their intersection therefore consists of consecutive even degrees, possibly empty. The [full record](../computations/familycheck120.log) lists every endpoint and the cardinality counting multiplicities. Four direct interval checks challenge the narrowest transition and the last transition without using interpolation. The terminal coefficients at these sites are distinct observables from the stationary pair and do not on their own resolve onset.
