# Theorem 92 under stress

Edition 103. This review refers to [Wide102.tex](../paper/Wide102.tex) (T, lines 1–80), [Startup102.md](Startup102.md) (S), [Chart102.md](Chart102.md) (C) and [Inversion102.md](Inversion102.md) (I). Lines count blanks. The inherited hypotheses are the resonant identities and profile construction, the critical frame, the bridge and limiting contour bounds, and inclusion arithmetic for the numerical checks.

**Verdict.** I found no invalidating step in the all-orders positivity proof under these hypotheses. The checks below make explicit where the order-one redundancy, the two logarithms, the band ends, the residual perturbation and the positive gap at the slit are needed. Part VI gives a quantitative derivative seed estimate for the subsequent calculation of the radius constant. That estimate uses the first-variation existence result of Theorem 93. No part of Theorem 92 depends on that derivative result.

## I. Rate interval and first coefficients

**T 3–18, C 7.** Write \(h=-\log(1-\epsilon)\), so \(z=-e^{-h/2}\) and the physical scaled order is \(S_n=nh/2\). The scalar equation in [Measure-review102](Measure-review102.md), Part I §2, has \(|G_{\alpha,-}|>.8\) and \(|G_x|<3\) on the indicated neighborhood for the latter bound. The Rouché comparison on the circle of radius \(5\cdot10^{-5}\) pays at most \(3(.51)10^{-5}+1000(5\cdot10^{-5})^2<.8(5\cdot10^{-5})\). On the inner disk \(|\epsilon|\le10^{-6}\), the Cauchy remainder costs at most \(5\cdot10^5|\epsilon|^2/(1-.1)\), below \(10^6|\epsilon|^2\). This uses only the scalar part of that proof. For \(g=\lambda_c-\lambda\le4.7\cdot10^{-20}\) the physical rate drops by more than \(g\) at \(\epsilon=g/4.75\), since \(4(1.2-10^6\epsilon)>4.75\). The resulting \(h\) is bounded by \(1.001g/4.75<10^{-20}\). Conversely, on this analytic branch any \(0<h\le10^{-20}\) gives \(|\alpha-\alpha_c|\le2h\) by the same scalar estimate. The explicit gap is sufficient. It need not equal the image of the full mesh interval.

**S 7–18.** The original conditions \(3.829\le\lambda<\lambda_c,\ \epsilon\le.001\) hold. At either parity \(m\epsilon\le S_n\), so §322 applies for the claimed small orders. The change of scale acts by a positive \(n\)th power on all contributions to the coefficient, including convolutions. At \(n=1\) no higher weight can occur.

**S 22–38, [startup102.py](../computations/startup102.py) 11–39.** Expanding \(J\) using \(yS'(y)=\cosh y-S(y)\) gives exactly the three arrays in S 29–31. Taylor coefficients of \(S^{(j)}\) at the origin are \(1/(k!(k+j+1))\) when \(k+j\) is even, and zero otherwise. Dropping the denominator \(k+j+1\) bounds every omitted series by the geometric majorant of the exponential tail after power 19. For \(j\ge3\), comparing derivatives two apart preserves parity, and \(s_{j-2}/s_j\ge j(j-1)/\alpha^2>3\). The potentially negative terms in positive weight therefore all come from the single factor of \(t\). For \(j=1,2\) the rational inequalities in the program keep the adverse sign of \(\chi^2-3\) and drop a positive term in \(d_{20}\). Direct substitution gives the quoted bounds.

**S 40–73, startup102.py 40–44.** In the even calculation the negative term \(d_{01}K\) costs at most \(2.475(.12)\) in units of \(P^2\). The missed cost if one dropped the even center would be substantial. The surviving leading margins are above .944 and 1.455, respectively. The inequality \(.18[P^3]_{2i+1}\le iP_{2i+1}\) suffices for the weaker \(8i\) used here. At a reduction of a triple in a higher power, \(i\le m\) by degree. Each additional pair of units therefore contributes at most a factor .008. Summing all absolute coefficients of the \(t\)-linear terms evaluated at the upper multipliers includes every odd/even binomial choice. The sum is at most \(2(1.12)\cosh(2.4)<13\). The losses below .104 leave the asserted margins .83 and 1.35. There is no use of Jacobian positivity to establish the center bounds. I reran the original [critical98.py](../computations/critical98.py) and the exact rational startup calculation.

## II. Discrete substitution and finite solution

**T 24–36, C 9–20.** At zero input the constant in the second residual vanishes since \(4/(1-r)=2+\chi+\coth\alpha\). This identity holds along the whole rate family. On \(|\xi|\le.25,\ |h|\le.0005,\ |\sigma|\le2\), the denominator \(1+h\sigma\) is at least .999 in modulus, and \(|(q+h)D|\le.0819\) on \(|D|\le1.3\). The logarithm in the shift equation is the power series at 1. Writing \(A=(1+\sigma\log d_0)/(1+h\sigma)\), the map is \(A\int_0^1 e^{thA}dt\). Its derivative in \(D\) is \(e^{hA}\sigma(q+h)/((1+h\sigma)d_0)\). The bounds 1.18 and .14 follow, including \(h=0\), and \(.25/\sqrt{1-.0819}<.27\). At \(q=0\) the solution \(D=(e^h-1)/h\) is in the same ball. Hence \(X'(0)=-e^{-h/2}\).

The number of free variables is \(2(60)-2+1=119\). Omitting one row is legitimate along the physical curve since the degree-one equation is homogeneous with matrix \(M(-\mu)\), first row nonzero and determinant zero. It would be wrong to impose the missing equation on both independent parameter variations. The cancellation of orders 1–60 at the base point uses §§355–356, including the order-five compatibility. Those are exact algebraic inputs. Intervals enclosing zero are only consistency checks.

**T 38–45, C 24–33, [jet102.py](../computations/jet102.py) 7–48.** At zero mesh \(D=1+\rho\log d_0,\ d_0=1+qD\). In the full equation distinguish the explicit occurrence of \(h\) in \(q+h\). The linearizations are
\[
 D_\sigma=\log d_0+\rho q D_\sigma/d_0,\qquad
 D_h=D^2/2-\rho D+\rho(D+qD_h)/d_0 .
\]
Thus \((d_0)_h=D+qD_h\), with the first term unscaled. Multiplying the coordinate differential by \(-X/(2d_0)\) reproduces the two substitution columns. The input columns scale by \(4^j\) and the output rows by \(4^{-j}\), as required by the norm. These are exactly representable binary powers. In the rate column, the term from the multiplier \(\alpha^{-2}\) vanishes in retained degrees, while \(-2R_1/\alpha\) must be kept above them. In this program the variable named h inside the series operations denotes the width perturbation. The two parameter columns are independent of that naming convention.

I checked the inverse a second way using the entrywise midpoint \(Z\) of the interval inverse. With the original interval derivative \(M\), the maximum absolute column sum \(\delta=\|ZM-I\|_1\) was below \(9.07\cdot10^{-76}\). For every admissible exact derivative the Neumann bound gives \(\|M^{-1}\|_1\le\|Z\|_1/(1-\delta)<862.279\), and \(\|M^{-1}K\|_1\le\|ZK\|_1/(1-\delta)<1.54870\) for the two data columns \(K\) in C. This also checks the side on which the preconditioner acts.

**C 35–48, jet102.py 50–87.** For any joint direction of norm one the input growth on the larger argument disk is at most \(R(1.08)^{60}\) at distance \(R=.0005\). Along the whole disk, the integral formula for \(b\) controls its removable division. The bound 500 holds for each combined residual including constant subtraction. For example each of \(e,b\) has modulus at most \(e^{2.32}<11\) and the multipliers of \(b\) have modulus below 4. Two directional disks of radius \(R/3\) about the short parameter segment fit in the joint ball. Their mixed Cauchy estimate costs \(4500/R^2\) per residual, covered by \(5000/R^2\). After coefficient extraction the number of retained scalar rows, 119, suffices in the sum norm. A bound on the displacement measured in the full space is \(10h+2h+h<15h\). At the largest mesh the nonlinear correction is below \(10^{17}h^2\), and the preconditioned Lipschitz constant is below .01.

I repeated the two fixed-point derivative recursions above through order 417, rebuilt \(X=-\xi/\sqrt{1+qD}\), differentiated \(e^{\alpha t}\cosh(\alpha(1+a))\) and \(e^{\alpha t}\sinh(\alpha(1+a))/(1+a)\) directly and used the midpoint responses as a cross-check. At radius .2 the sums over degrees 61–417 in the two equations, respectively, were approximately \((2.60756\cdot10^{-23},1.22412\cdot10^{-24})\) in the rate direction and \((5.53368\cdot10^{-23},3.75587\cdot10^{-24})\) in the mesh direction. The outward certificate itself uses the full interval responses. For either direction the combined norm with its input parameter is below 3. The Cauchy estimate for degrees from 418 on is therefore \(1500(.8)^{418}/(.2R)<10^{-32}\). The high nonlinear contribution at the largest mesh is bounded by
\[
 \left(500\cdot10^{17}/R+1000(15/R)^2\right)10^{-40}(.8)^{61}/.2
 <6.2\cdot10^{-23}.
\]
Adding the base \(4\cdot10^{-25}\) and both linearly scaled variations stays below \(6.3\cdot10^{-23}\). The factor \((5|\xi|)^{61}\) is available because the final residual cancels through degree 60 on the physical curve. An estimate on the unprojected Taylor remainder alone would lose the necessary scale.

## III. The frame and the periodic coordinate

**T 49–60, C 52–67.** Expanding the determinant of \(M(x)\) from §353 gives constant term \(D_*=(\chi^2-3)S+2\chi S'\), with \(S,S'\) evaluated at \(\alpha\), and leading term \(rD_*x^2\). The scalar bounds of Part I and S imply \(D_*<0\). On the physical curve the factorization is therefore \(D_*(1+x/\mu)(1+r\mu x)\). The displayed columns solve the corresponding first rows and form an eigenbasis since the eigenvalues are distinct. The first column has positive reciprocal denominator bounded below by .7. The two columns change by less than \(50h\) in row norm. In particular the denominator estimate for the first column uses \(1-\mu\le h\). There is no requirement that the first derivative of the perturbed quotient vanish.

At \(|\xi|\le.2\), write \(D\) as the integral in Part II. Then \(|d_0-1|\le.053\), so \(|\log d_0|<.055\). At fixed \(D\), \(|A|\le1.12\), \(|A_h|<6\) and \(|A_\sigma|<.06\). Differentiation of the integral bounds the two partials of the map by 10 and 1. Comparing fixed points gives \(|\Delta D|\le20h/(1-.14)\) and \(|\Delta d_0|<3h\). The derivative of the inverse square root on that disk has modulus below 1. This is more than sufficient for \(|\Delta X|<20h\). Cauchy on radius .27 at radius .21 gives the claimed derivative bound 15 and the net input discrepancy \(310h\).

On the real parameter segment the unshifted multiplier \(\chi-2-t\) has modulus below 2 since \(\chi>.74\) and \(|t|\le.7\). In the second row after scaling by \(\alpha^{-2}\) each input derivative costs at most \(4\cdot12/.95^2\), each mixed input derivative \(5\cdot12/.95^2\). For one real rate derivative of one input derivative a bound per entry is
\[
 2.34(4\cdot12)+(4\cdot12(2+2.4)+12)/.95^2<400.
\]
In the delayed row use 4 in place of 2 for the multiplier, along with \(r<.03,\ |r'|<.12\). This proves the row norm and Lipschitz bounds in C 64–65. Combining with the frame change and the change in \(X\) gives the two \(2\cdot10^6h\) bounds. Using the critical inverse norm \(5/2\), the two matrix equations give \(\|\Delta(Q^{-1}V)\|\le3(1+1.2)\,2\cdot10^6h<10^8h\). The constant diagonal change is below \(.51h\) directly from \(e^{h/2}\) and \(r\mu\). Subtract this constant before applying Schwarz on radius .2. For the remaining term
\[
 10^9 h|\xi|\le .1|\xi|^2+2.5\cdot10^{18}h^2
 \le .1|\xi|^2+.025h.
\]
The critical first-row excess is at most \((19/4)|\xi|^2\) by [infinity100.py](../computations/infinity100.py) 53–57 and the exact vanishing of the constant and linear coefficients of the excess. This explains the slack in (4).

**C 69–98, [bounds102.py](../computations/bounds102.py) 6–19.** Estimate with \(v\) reduced to \([0,\pi/h]\), retaining the unreduced phase in the half-exponential. At \(b=hv\in[0,\pi/2]\) minimize \(|1-de^{-ib}|\) over \(d\ge0\) at \(d=\cos b\). The derivative of \(\sin b-1+e^{-b}\) has sign of \(e^b\cos b-1\), positive then negative. Its values at the ends and the minimum 1 for the chord above \(\pi/2\) prove \(\phi(v)\le|p|\). Also \(|\phi(x)|\le |p|\) by the reverse triangle inequality. For negative \(x\), \(d\le e^{.1b}<1.37\). The bracket in C 96 has negative second derivative. Its endpoint at \(\pi\), divided by \(\pi\), is above .12. For \(v\le200\) its ratio to \(b\) is above .69 by the small exponential bounds. The two alternatives \(v\ge25,\ x\ge-.1v\) and \(x\ge20\) give \(W\ge36,\ T\le.04\). They also give \(W\ge .12v\), which will cover the reduction across the band ends.

**C 99–104.** If \(x<0\), monotonicity of \((e^{.1b}-1)/b\) gives \(\Re p\ge-.118v\). The minimum chord for \(d\ge1\) is now \(2\sin(b/2)\ge2b/\pi\). Thus \(\Re p/|p|\ge-.118\pi/2\) when \(p\ne0\), and the distance to the negative ray is at least \(.98|p|\). For \(x\ge0\) the real part is nonnegative. At \(|p|\ge1000\), \(3\log(2|p|)/|p|<.023\). The fixed-point disk in C is well inside the principal branch. The exponential correction and its derivative are below the bounds there since \(h(\log(6/h)+\pi)\le10^{-20}(\log(6\cdot10^{20})+\pi)\). The lower bounds on \(U,u\) follow, and \(20+1.8|p|\le2.1|U|\).

For \(|p|\le1000\) the local variable satisfies \(|x|,v\le1001\). Use the reduced \(y\) in this comparison. At \(x\ge20\) the limiting fixed point has real part above 26. If \(v\ge25\) but \(|U_0|\le25.5\), then \(|\arg U_0|\ge\arcsin(25/25.5)>1\), contradicting \(|\Im U_0|=v+\rho|\arg U_0|\). The implicit equation on \(|U_0|\ge25.5\) gives \(|y|/2\le|U_0|\le2|y|\), using \(\rho(\log |U_0|+\pi)<|U_0|/2\). The center displacement bound follows from \(|\sigma'-\rho|\le14h\), the first exponential remainder at \(hy\), and the second at \(h\sigma'\log U_0\). Contraction on the stated disk holds with derivative below .09. At \(|p|=1000\), \(|y|\) differs from 1000 by at most \(h|y|^2\), so the entire small disk fits in the first by \(1.89(\log(2001)+\pi)<3\log(2000)\) with room. Strict inclusions give agreement on a neighborhood. For the upper estimate on \(W\) use \(x\le\Re U_0,\ v\le|\Im U_0|\), then \(20/25.5+\sqrt{1+.8^2}<2.1\), even allowing for \(|U-U_0|\). This argument does not compare against a limiting root a whole period away.

**C 106–110.** On the intermediate disks \(|hy|\le.002\). Thus \(|p-y|\le h|y|^2\le.002|y|\). When \(|p|\ge1000\), the sum of the two logarithmic corrections and this discrepancy is below \(.06|y|\) by the worst ratio at \(|y|\ge1000/1.002\). Both roots and the joining segment stay off the negative axis and the fixed-point derivative along the segment has modulus below .09. The bound \(|U-U_0|\le10h|y|^2\) follows by moving this Lipschitz term to the left. The segment has modulus at least \(.48|y|\), giving the stated \(50h\sqrt{|y|}\) comparison of coordinates. At larger heights the reduced height on a disk about \(v_0\le H\) is at least \(.92v_0\), because distance to \(2H\mathbb Z\) is 1-Lipschitz. For \(x<0\) use \(.977(2/\pi)(.92)/1.37>.3\). For \(x\ge0\) and \(b\le\pi/2\) use \(\sin b\ge2b/\pi\). For larger \(b\), \(|1-de^{-ib}|/d\ge\sqrt2\), giving \(.977\sqrt2(.92)/\pi>.3\). The sharper last estimate is necessary if one uses precisely the stated .3.

**C 112–120.** The equation for \(U\) gives \(1+hu=e^{hy}U^{h\sigma'}\), so \(\xi^2+h=(1+hu)/u\ne0\). For \(w=u(y+1)/u(y)\) define \(D=(w-1)/(\xi^2+h)\). Then \((1+hu(y+1))/(1+hu(y))=1+hD\). The segment bound on the logarithmic derivative follows from \(U'=e^{-hy}/(1-\sigma'U^{h\sigma'}/U)\) and \(1/(25(1-.09))<.045\). Consequently
\[
 \log w=h+\log U(y+1)-\log U(y),\qquad
 1+hD=e^{\,h(1+\rho_h\log w)/(1+h\rho_h)} .
\]
Here the first logarithm has modulus below .046 by integrating on the horizontal segment. This gives \(|D|<1.3\) and identifies the unique small solution of the shift equation. The square root sign follows from the same logarithm difference. Dropping the phase in the half-exponential when reducing \(y\) modulo \(2iH\) would lose the exchange of characters and invalidate folding.

## IV. Analytic solution and compact continuation

**T 62–66, C 122–142.** For the weighted space use both characters and the actual quotient at the corrected coordinate. The ratio of the successor weight to the present one is \(e^{-h}(1+\phi(1)T)^{-18}\). Also \(5/|u|\le10.5 T\). After multiplying by \(1+17.9T\) the part at \(h=0\) of the claimed linear slack is \(3.4T-71.6T^2\), nonnegative for \(T\le.04\). Replacing \(e^{-h}\) by \(1/(1+h)\) leaves as further slack
\[
 h\left((.8-4T-.2h)(1+17.9T)-.6\right)\ge0 .
\]
The nonlinear Lipschitz cost follows from \(2\cdot3\cdot10^5\cdot24^2\cdot3<2\cdot10^9\), and \(E/T\le36\cdot10^{-17}\). For the free term division by \(ET\) gives the factor \(W^{19}/d^2\). The estimate \(W\le2.1d|u|\) leaves \(d^{17}\) and \((25/|u|)^{11.5}\), as stated. At unit damping the scalar factor is below .884. When \(|p|\le1000\) the extra factor is at most \((1+1000h)^{17}\), while for larger \(|p|\) we can use \(1.37^{17}(25/700)^{11}\). The sum of the Lipschitz contributions is bounded by \(1-3T-.2h\). Its supremum is strictly below one for each \(h>0\), which suffices. There is no uniform strict gap as \(h\downarrow0\).

**C 144–148.** At the right end \(p\to1/h\) uniformly in the reduced imaginary part. The limiting equation is \(hU=U^{h\sigma'}\), whose large solution is \(h^{-(1+h\rho_h)}\). By the fixed-point uniqueness and invariance of the equations the two characters are conjugation symmetric and exchanged under the half-period. The positive character descends under \(b=e^{-hy/2}\), with full period \(4\pi i/h\). It is bounded near \(b=0\), and the correction there is \(O_h(|b|^2)\). Thus the leading coefficient of the center in \(b\) is \(l_h h^{(1+h\rho_h)/2}>0\). The two negative roots of the matrix determinant found in Part III exclude any additional kernel at \(z^n,\ n\ge2\). The original argument shift is exactly \(b\mapsto-\mu b\), giving coefficientwise uniqueness with this leading coefficient. The \(O_h(|b|^2)\) estimate alone does not identify all higher jets. That further conclusion in Theorem 93 uses the order-60 residual and the same invertibilities.

**T 69–70, I 7–15, [compact102.py](../computations/compact102.py) 9–25.** The right seed disks have \(|y|\le40\) and \(x\ge23\). The direct coordinate and polynomial change costs at most \((10+750\sqrt{40})h\). The two corrections cost at most \(6.01\cdot10^{-17}\) and the limiting seed polynomial error is below \(10^{-17}\) by [Contour100](Contour100.md) 39–43. This is less than the stated allowance \(2\cdot10^{-16}\).

Use the second residual **without** the factor \(1/\alpha^2\) on these tiles. For the present and delayed \((A,T)\) in the indicated input boxes, \(e^{1.36}\cosh(2.36)<22\) bounds \(e\) and \(b\) via their integral formulas. With \(D=22(4.72)\), a valid rate derivative bound is
\[
 D(1+2.63)+22+.023[D(1+4.36)+22]+.092\cdot22(1+4.36)<1000.
\]
This also dominates the first row. The change is therefore below \(2\cdot10^{-17}\) on the entire input balls before preconditioning. Cauchy on the two current-variable disks of radius .009 gives preconditioned derivative change at most \(2\cdot34\cdot2\cdot10^{-17}/.009<10^{-12}\). In the self-map estimate pay the uniform parameter error on the full pair of input balls and use the critical gain and nonlinear remainder. For uniqueness the augmented derivative bound suffices. This avoids charging the parameter error only at the center of a disk.

The string replacements have explicit multiplicity checks. Importing [axis101.py](../computations/axis101.py) after installing the modified solver captures that solver in its checked wrapper. This test must be run in a fresh process. For the two vertical lines the observable error from the common proposals is at most \(2(200)(7\cdot10^{-12})\) and \(2(200)(5.1\cdot10^{-11})\), respectively, plus at most \(4\cdot10^{-12}\) for the two direct parameter effects in \(J-J(0)\). This fits the claimed bounds. The overlap argument uses the larger uniqueness balls checked at shared edge midpoints and the regular implicit function theorem, including the first interface with the right seeds. Analytic continuation on the common upper and lower bands agrees with the global branches from Part III by the identity theorem.

**I 17–22, compact102.py 26–39.** The two delayed disk evaluations each make 22 shifts. The allowance for delayed data precedes the Cauchy derivative estimate. Enlarging the current parameters after constructing the delayed data includes the parameter effects at the present step separately. For the central delayed proposal, \(10(4.4\cdot10^{-13})+10^{-16}<10^{-10}\). This suffices for the error test used in Contour100 §3. The nominal rate in the real-edge quadrature requires a further \(2\cdot10^{-12}\) in the \(J\) jump, whose total cost in the weighted integral is at most \(9(5/16)e^{15/16}(2\cdot10^{-12})<2\cdot10^{-11}\). The stationary value has negative real derivative throughout the collar. At the right anchor the selected solution is real by continuation from the right. Its center lies below .8791 and no root in the stationary disk can occur there. This fixes the smaller root and hence the sign on the upper lip. The positivity of the real part of the reduced \(J\) derivative transfers that sign to \(J\).

**Stress run.** In memory I reran the compact calculation at 512 bits, replacing all four comparisons of the proposal norms with binary 1.35 in the imported solver by comparisons with the Arb input B('1.35') and requiring every input series to have precision at least 30. All 1,783 steps passed. The maximum error over the tiles was below \(5.04808\cdot10^{-11}\), on the right-hand tiles at \(x=2\) below \(6.54844\cdot10^{-12}\), and on the delayed disk below \(4.32739\cdot10^{-13}\). The two quadrature bounds before the direct parameter allowance exceeded .3769906 and 1.6181753. In the archived verifier the binary comparison would also be safe with the weaker bound 1.350001, since \(1.350001+.009<1.36\).

## V. Inversion

**T 72–76, I 26–44.** For \(|A|,|T|\le.7\), putting \(H_1=1+A\) and \(B_1=\chi-T\) gives \(|H_1|\le1.7,\ |B_1|<1.45\). In S 24, bounding \(S,S',S''\) by 6, the derivative at fixed inputs in the physical rate parameter \(\alpha\) has modulus below \(2(1.45)6+(1.7^2+1.45^2+4)6(1.7)+2(1.7)6+2(1.45)1.7^2(6)<200\). Charging this for both the observable and the subtracted constant easily fits \(10^4h\). The interval \(26\le v\le60\) now uses \(|y|\le61\) and the seed comparison. On the disks of radius \(.08v\) from \(60\) to \(10^{17}\), \(|y|\le1.2v\) and \(\phi(x)\ge-.08v(1.001),\ \phi(v_*)\ge(.92-.001/2)v\). The real lower bound on \(W\) in I 30 follows. Each polynomial variation costs at most \(10h+750h\sqrt{1.2v}\). Multiplication by 200 and addition of both corrections and the direct rate error gives \(D(v)\). Above \(10^{17}\), even on a disk crossing \(H\), \(W\ge.12(.92v)>.1v\). By the zero constant, each polynomial costs at most \(.7/(.27\sqrt{.3v})\), so the bound \(5000/\sqrt v\) for either observable is ample.

Combining the characters before integration gives \(Q(y+2iH)=(-1)^nQ(y)\), with the same sign for the derivative. Thus the values of \(e^{iSv}Q\) and of \(e^{iSv}Q'\) coincide at opposite band ends. The two upper boundary terms vanish in the real half-integral by conjugation. Integrate by parts twice before splitting the absolute derivative integral at \(L=10^{17}\). There is no endpoint term at \(L\). The bound for each second derivative is \(2D(v)/(.08v)^2\) on the common part, with a factor two for the characters. The two independent last tails use both bounds \(5000/\sqrt v\). I reran [bounds102.py](../computations/bounds102.py). The resulting total vertical comparison costs are below \(4.86\cdot10^{-7}\) at \(S=.001,\ x=2\) and \(1.10\cdot10^{-6}\) at \(S=3,\ x=3/2\). All error terms used decrease or remain constant with increasing \(S\).

**T 78–80, I 48–63.** Full discrete character projection has factor \(4\pi/h\), readily seen by applying it to a single mode. Taking the real half-ray gives \(2\pi/h\) as in I 48. The limiting parity density instead gives \(2\pi\) in the real half-ray. Below three the bridge estimate uses the exponents \(q_i-1+\rho S\), with \(q_i=1\) or \(1/2\). For \(S<1\) one has \(S^{q_i-1+\rho S}\ge S^{2S}\ge e^{-2/e}\). From 1 to 1.5 the exponent is positive. Above 1.5 and 2.5 the lower exponents are 2.3 and 4.2, respectively. Log convexity bounds the three gamma denominators by \(24,720,5040\). The limiting integral exceeds \(2\cdot10^{-6}\) on each part, enough for the weaker bound stated.

For \(S\ge3\) the plus slit is traversed on the upper lip with jump \(-\Im F_+\) and the lower lip is its conjugate. The small circle has vanishing contribution. The grid jump retained on \([3/2,29/16]\) is bounded below by the value at 3 by monotonicity. For the signed continuum vertical term, at \(S=3\) the lower numerators are \(-.278,-.569\). Their slopes are positive and division by \(S^2\ge9\) preserves the lower bounds \(-.278/9,-.569/9\). Combining with the **grid** cut gives margins \(.097/9,1.048/9\) before the comparison cost. Comparing colliding roots at distinct folds was never needed. Reconstruction uses the positive hat and chord factors as in §308. The [integer endpoint calculation](../computations/global102.py) again gives a distance between \(6\cdot10^{-21}\) and \(7\cdot10^{-21}\) below onset. The compact decision remains a separate problem.

## VI. A derivative seed at a finite cutoff

This additional estimate uses the derivative existence and decay of [Shift102](Shift102.md), Part 2. It is useful for the numerical evaluation of \(K\) because a bound on the undifferentiated germ alone does not control its first variation. The estimates apply on the real ray, with either starting character and alternating signs at successive unit shifts.

Write \(x\ge100,\ u=x+\rho\log u,\ \xi=\pm u^{-1/2}\), and \(r_x=(25/x)^{30}\). Let \(F_h(x)\) denote the true input pair in the discrete coordinate and \(f_h(\xi_h(x))\) the degree-60 proposal. All quantities without a mesh subscript below are critical. Write \(P_x=P(\xi(x))\). For \(\partial=\partial_x\) at \(h=0\), or \(\partial=\partial_h|_{0+}\) at fixed \(x\), one has
\[
 \|P_x^{-1}(F_0-f_0(\xi))\|\le10^{-25}x r_x,\qquad
 \|P_x^{-1}\partial(F_h-f_h(\xi_h))\|\le10^{-19}x^3 r_x. \tag{8}
\]
The second norm uses the actual input derivative with the frame applied **after** differentiation. Multiplying either bound by 3 is sufficient in input coordinates. These constants do not require analyticity of the true solution on any disk in the mesh.

**Value.** The coarse error bound from Infinity100 is \(3E_x,\ E_x=10^{-17}(36/(x+20))^{20}\). Denote by \(C_*,B_*\) either the Jacobians at the true pair and successor or their averages on the segments from the proposals to those pairs. The star denotes the choice of evaluation, not an adjoint. Put \(Q_*=C_*P_x,\ V_*=B_*P_{x+1}\) with the opposite sign at \(x+1\). The norms of the changes from the polynomial matrices \(Q,V\) are bounded by \(9000 E_x\) using Part III. Consequently
\[
 \|Q_*^{-1}\|<3,\qquad
 \|Q_*^{-1}V_*\|\le1+5/x+3(9000E_x)(2+5/x)\le1+6/x.
\]
Here \(xE_x\le36\cdot10^{-17}\). Iterating this inequality for \(j\) successive gains costs at most \(((x+j)/x)^6\) by the binomial theorem and telescoping. On the segments the framed forcing is bounded by \(3\cdot4\cdot10^{-25}(25/u)^{30.5}\le6\cdot10^{-25}r_x\). The terminal difference vanishes after propagation, by the coarse error and the sixth-power gain. More generally, for forcing \(C x^a r_x\), \(a<23\), the propagated sum is bounded by
\[
 C x^a r_x\left(1+\frac{x}{23-a}\right), \tag{9}
\]
by summing \((1+j/x)^{a-24}\) against its decreasing integral. Using \(a=0\), \(6(1/100+1/23)<1\) proves the first inequality of (8).

**Coordinate derivatives.** On this ray \(x\le u\le2x\), and differentiating the logarithmic equation of Shift102 gives
\[
 u_x=(1-\rho/u)^{-1},\qquad
 u_h=\frac{u^2/2-\rho u+\rho'_0\log u}{1-\rho/u},\qquad
 \partial\xi=-\xi\,\partial u/(2u)
\]
at zero mesh. Since \(|\rho'_0|<2\) by the finite linear calculation, \(|\partial u|\le u^2\), \(|\partial\xi/\xi|\le x\) and \(|\partial\xi|\le\sqrt{2x}/2\). The same bound on \(\rho'_0\) follows from the quintic computation. The partial derivative of \(f_h\) at fixed coordinate costs at most \(1.55(1+1.3)\) on radius .2 by C 26. With the critical polynomial derivative below 15 this gives \(\|\partial[f_h(\xi_h)]\|\le12\sqrt{x}\).

For the derivative of the defect, use the **physical** parameter combination of the two variations in C 44. Its low orders vanish by the physical determinant. The high orders at radius .2 cost less than \(1.4\cdot10^{-22}\) after including the tail and the factor \(1+1.3\). For \(\partial_x\) this direct variation is zero. To differentiate the critical residual in its coordinate, write \(R_0(\xi)=(5\xi)^{61}g(\xi)\) with \(\|g\|\le4\cdot10^{-25}\) on radius .2. At \(|\xi|\le.1\), \(|\xi|/(.2-|\xi|)\le1\). Cauchy for \(g'\) gives
\[
 \|\partial[R_h(\xi_h)]\|
 \le (1.4\cdot10^{-22}+62x\,4\cdot10^{-25})(25/u)^{30.5}.
\]

**Transport of derivatives.** Subtract the differentiated true and proposal equations. The homogeneous part uses the actual Jacobians above. In addition to the defect derivative, the source has, for each of the two input pairs, one Jacobian difference applied to the derivative of the proposal and one direct parameter derivative difference. Both differences cost at most \(1000\) times the actual input error, using the estimates of Part III including the mixed rate derivative. The rate changes with derivative of modulus below 2, or zero for the spatial derivative. With \(xr_x\) decreasing, an upper bound on the preconditioned source is
\[
 3\|\partial[R_h(\xi_h)]\|+
 3\cdot2\cdot1000\,(3\cdot10^{-25}x r_x)
       (12\sqrt{x+1}+2)
 <4\cdot10^{-20} x^{3/2}r_x.
\]
The terminal error in this derivative equation tends to zero after propagation. For \(\partial_x\) apply Cauchy on unit disks to the critical analytic error \(O(x^{-20})\). For \(\partial_h\), Shift102 gives \(O(x^{-16})\) for the derivative of the correction and \(O(x^{-18})\) for its value in the frame \(P(\xi_h)\). Differentiating that frame costs \(O(\sqrt x)\). The inverse of \(P_x\) stays bounded as \(\xi\to0\). These bounds beat the sixth-power gain. Applying (9) with \(a=3/2\) proves the second inequality of (8).

The order of these operations matters. Taking only the coarse critical bound and dividing by a small mesh could result in an unbounded estimate. Here the existing differentiability theorem identifies the solution of the linearized recurrence, while the explicit summation controls its size.


## VII. Independent checks on the numerical derivative transport

For [constant103.py](../computations/constant103.py) the width, center and their derivatives are in physical input coordinates, with errors measured in the frame of the step being evaluated. The sign \((-1)^j\) at shift \(j\) starts from the positive character at the fold. The choice \(j\ge19\) gives \(x>20\) in the right region. For smaller positive indices the code locates the point in the verified tile of the appropriate character and uses its upper edge value on the real axis, where that character is regular. Each trial Newton solve supplies only a proposed value.

Let \(J_*,V_*\) now be the separate averages of the **unscaled** current and delayed Jacobians on real line segments from the proposals to the selected branch. These belong entrywise to the interval matrices in the value transfer, by convexity of intervals. If the multiplier of the current frame \(F\) is \(L=(J_*F)^{-1}\) and the preceding frame is \(Q\), the exact error in the current frame is bounded by
\[
 \|L\,\mathrm{defect}\|+\|LV_*Q\|\,e .
\]
The code checks invertibility on the full enclosure. No vector-valued pointwise mean-value theorem is needed. The coarse real branch bounds make this a refinement of an already specified solution. The first variations at the refined values use the actual enclosed Jacobians in place of averages. The forcing from the scalar rate derivative is zero for the spatial derivative and \(-a_0(\partial_\alpha\mathcal C+\partial_\alpha\mathcal B)\) for the mesh derivative. In particular differentiating \(-r f\) gives \(r(4f-f_\alpha)\). One can freeze the frames point by point throughout this calculation because the equations are differentiated in the physical coordinates before framing. The reverse row accumulation computes the same affine recurrence, with the source at each step charged before multiplying the row by that step's matrix.

For the scalar stationary test, \(F_{TT}>2\) on the interval containing both the stationary point and the trial point. Hence the displacement is bounded by \(|F_T|/2\) and the change in the value on going to the minimum is at most \(|F_T|^2/4\). This proves the stricter safe endpoint tests with \(|F_T|^2\) in the verifier. The derivative at the stationary value uses the elimination
\[
 q\longmapsto q_2-(J_{21}/J_{11})q_1 .
\]
It accounts for the width derivative at fixed center. The center derivative drops out by stationarity. Thus the derivative of the moving collision is \(-F_h/F_y\), with both partials computed after this elimination. The formal derivatives used at zero mesh can be obtained from the one-sided expansion of the delayed solution because that expansion is uniform on a complex disk in the **continuation variable**.

I stress-tested the arithmetic in memory with 512-bit compact arithmetic and 520-bit transport, lengths 723 and 798, half-width \(10^{-49}\), and ten times the stated terminal value and derivative allowances. I also replaced the rate derivative of the exponential terms by direct differentiation of the two scalar exponentials. Both the forward and reverse checks passed. The forward intervals lay within \(4\cdot10^{-42}\) of \(0.30149550883888390063821014970333638626941\). This is a cross-check of the archived certificate, with the same analytic hypotheses.

## VIII. Dependence on the degree of the polynomial coordinate

The following finite comparison is useful if higher derivatives are sought by increasing the degree. It only requires polynomial solutions with the exact low-order compatibility, not a globally convergent family of coordinate choices. It also explains why fixing the last odd coefficient to its critical value is harmless for the first variation.

Let two such analytic polynomial families both have degree at least \(2m+1\), \(m\ge2\), agree through that degree at zero mesh, and have zero cubic center coefficient for all meshes. Write \(\beta=(1+h\rho_h)/2\) and \(\widetilde\beta=(1+h\widetilde\rho_h)/2\). Let \(T_j(h)\) be the center coefficients in the first family with \(l_h=T_1(h)\), and use tildes for the other. Assume the positive linear normalizations agree at \(h=0\). Then
\[
 \beta-\widetilde\beta=O(h^{m+1}),\qquad
 \rho_h-\widetilde\rho_h=O(h^m),\qquad
 \log(l_h/\widetilde l_h)=O(h^{m+1}). \tag{10}
\]
In particular their translations in the continuation variable differ by only \(O(h^m|\log h|)\).

To prove this, for a fixed positive mesh use \(\xi=v(1+\xi^2/h)^\beta\) at the right germ, with physical argument \(l_h v\). Triangular uniqueness identifies coefficients through the common degree because the substituted polynomial has zero residual through that degree. In the normalization \(t_1=1\), put \(t_3=[w^3]t(w)>0\). Then \(t_3=\beta/(h l_h^2)\). Set
\[
 z=\sqrt{\beta/h}\,\xi,\qquad
 u=\sqrt{\beta/h}\,v,\qquad
 W_\beta(z)=z(1+z^2/\beta)^{-\beta}.
\]
Here \(u\) is a new local argument. Thus \(u=W_\beta(z)\) and the physical argument is \(u/\sqrt{t_3}\), independent of the choice of coordinate. The odd part of the center multiplied by \(\sqrt{t_3}\) is
\[
 \Theta_\beta(z)=z+\sum_{j=2}^m
    (h/\beta)^j\,\frac{T_{2j+1}(h)}{l_h}\,z^{2j+1}
       \pmod{z^{2m+3}} .
\]
Odd substitution preserves parity. Hence \(\Theta_\beta=\Theta_{\widetilde\beta}\circ W_{\widetilde\beta}^{-1}\circ W_\beta\) through degree \(2m+1\). These coefficient identities are analytic at \(h=0\).

Suppose \(\beta-\widetilde\beta\) has first nonzero term at order \(h^r\). To that order \(W_{\widetilde\beta}^{-1}\circ W_\beta-z\) has the same leading scalar term multiplied by
\[
 \left.\frac{\partial_\beta W_\beta(z)}{W_\beta'(z)}\right|_{\beta=1/2}
 = z\big(2z^2-(1+2z^2)\log(1+2z^2)\big).
\]
This follows by differentiating in the last parameter at coincident parameters. At zero mesh \(\Theta_{\widetilde\beta}\) is the identity, so the same leading contribution occurs after composition with it. The coefficient of \(z^{2m+1}\) in the displayed multiplier is \((-1)^{m+1}2^m/(m(m-1))\ne0\). On the other hand, by equality at zero mesh the direct coefficient difference in \(\Theta_\beta-\Theta_{\widetilde\beta}\) is \(O(h^{m+1})\). Thus \(r\ge m+1\). If the difference is identically zero the same conclusion is automatic. The remaining assertions in (10) follow from the definition of \(\beta\) and the cubic identity. Finally the scale is \(l_h h^\beta\), and translation divides the log ratio of the scales by \(h/2\), proving the stated order.

As a separate algebra check I varied the degree in the finite system in memory through \(12,16,30,48,60,62,70\), fixing degree three and the last odd center coefficient each time. All seven linearizations gave the same displayed \(\rho'_0=-1.4292074392334992827273931\) to 24 decimals. Formula (10) gives the reason for this agreement. It does not by itself justify exchanging a limit of polynomial degrees with a positive-mesh solution.
