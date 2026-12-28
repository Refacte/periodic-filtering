# Theorem 142 and the weighted first jets

This audit refers to the unchanged line numbers of [Slope114](Slope114.md) and [slope114.py](../computations/slope114.py). I found no change to the claimed interval for the negative endpoint. The argument below makes explicit the norms, the effect of the moving terminal state, the coordinate inversion, the cut comparison and the identification on a high line. It uses the critical frame estimates of [Horn109](Horn109.md), the chart identities and block estimates reviewed in [InfinityCheck114](InfinityCheck114.md), the end construction in [Endpoints111](../paper/Endpoints111.tex) and the certified first two physical coefficients of [Prefix113](Prefix113.md). These remain inputs. The analytic part below is a mathematical proof audit. It has no end-to-end Lean verification.

## 1. Transfer and orientation, lines 7–36

The product in the negative amplitude in Section 538 is \(U_* i\pi L_*\) with a **plus** sign. The two harmonics are conjugate coefficient by coefficient, so their product extends holomorphically in the formal mesh. Using the modulus of a mesh-dependent scalar off the real axis would be incorrect. The moment
\(\int_R^\infty e^{-\zeta y}y^{-j-1}\,dy\)
has log coefficient \(-(-\zeta)^j/j!\), as follows from its \(j\)-th derivative and the \(j=0\) case. Substituting \(\zeta=(a-t)/z\) cancels the direction \(z^j\) from the amplitude. The orientation of a given edge is common to the constant and linear coefficients. The factor in [Jump109](Jump109.md) is
\[
 (h/(2\sinh(h/2)))^2\exp\{t(1/\epsilon-1/h)\},\qquad \epsilon=1-e^{-h}.
\]
The prefactor is even with value one. The difference of reciprocals is \(1/2+h/12+O(h^3)\). Thus the ratio of the linear to the constant log coefficient at \(a\) is
\[
  s_a=1/2+a/12+\Im C'_a(0)/\Im C_a(0).
\]
Here \(1/2\) comes from variation of the degree-zero moment with \(t\). Both mesh variables have derivative one at zero. As an independent check, the residue in line 29 transforms under \(d\epsilon=e^{-h}dh\) to
\((h/\epsilon)e^{a(1/\epsilon-1/h)}C_a(h)\,d\epsilon/\epsilon^{j+1}\).
The signs in the two formulas for the relative derivative agree.

For \(x=t/a\) the coefficient of \(x^k\) in \((1-x)\log(1-x)\) is \(1/(k(k-1))\) for \(k>1\). Its multiplier is \(-a\Lambda'_a(a)\), while the leading contribution is \(-\Lambda_a(a)/k\). The ratio is \(as_a/(n-2)\) for \(k=n-1\). The negative endpoint and the negative slope give a positive ratio. At \(n=234\), already \(2\pi^2(29.24)/232>2.48\). At 233 the denominator is smaller.

## 2. Force, solution and jet norms, lines 40–49

Write \(G(g)=\sum_j r_j^{3/2}\|g_j\|_\infty\) and \(U(v)=\sup_j\max(|d_j|,r_j^{3/2}|b_j|)\). A safe convention on the lifted spaces is
\[
 G_\eta(g)=G(g_0)+\eta G(g_1),\qquad U_\eta(v)=U(v_0)+\eta U(v_1).
\]
They dominate the corresponding sums or maxima of coordinatewise scalar jet norms. In a single local equation the maximum of the coordinatewise scalar jet norms suffices. A two-component vector in that maximum norm may cost twice as much in the sum of the two coefficient norms. We avoid reversing this inequality. In particular, in the forcing sum below we count both coefficients, and the mesh difference has only a linear component.

Let \(R\) be the finite critical inverse with the degree-60 terminal state held fixed. For each suffix of the track, (2) of Horn109 bounds the sum of the weighted argument increments and fast maxima by
\(4(2\cdot10^{-18})/(1-1.04/4)<2\cdot10^{-17}\).
The time increments cost an additional factor 100. Each of the finitely many local contractions is holomorphic in all the forcing components, with the same branch throughout \(G\le10^{-18}\). Thus \(U(R)<2\cdot10^{-15}\) on this ball, uniformly in the number of steps.

On \(G\le10^{-19}\) use complex lines of radius \(8\cdot10^{-19}\). Cauchy gives \(\|DR\|\le2500\). Twice the bound \(2!(2\cdot10^{-15})/(8\cdot10^{-19})^2\) bounds \(\|D^2R\|\) by polarization, hence \(\|D^2R\|\le1.25\cdot10^{22}\). The actual lifted map is
\[
    R^\sharp(g)=(R(g_0), DR(g_0)g_1).
\]
On \(G_\eta\le10^{-20}\) its norm is below \(4\cdot10^{-15}\), and its Lipschitz constant is at most \(2500+1.25\cdot10^{22}10^{-20}<10^5\). This calculation retains the mixed term from changing the constant jet. Cauchy on a forcing ball at the critical rate suffices. No mesh disk of uniform radius as the length grows is assumed.

In fact the mesh perturbation is triangular. Write \(C_h,B_h\) for the actual two blocks, with second rows divided by \(\alpha(h)^2\). Use \(C_0,B_0\) as analytic functions of the state even on jets. For any state jet \(Z\),
\[
 (C_h-C_0)(Z)=\epsilon\,\partial_h C_h(Z_0)|_{h=0}
\]
and identically for \(B\). Thus the zeroth solution is determined first, then the force correction uses only its constant states. With actual right endpoint \(Z_m\) and fixed critical one \(Z^c_m\) the additional rightmost force is \(B_0(Z^c_m)-B_0(Z_m)\), alongside \((B_0-B_h)(Z_m)\). This counts a change of terminal state exactly once.

For a direct check on the block estimates, write \(W=1+A\) and express \(g,b_*\) as the average of \(e^{\alpha(T\pm t W)}\) at \(t=1\) for \(g\), or integrated over \(0\le t\le1\) with prefactor \(\alpha\) for \(b_*\). On the .61 state disk the exponent before multiplication by the real critical rate has modulus at most 2.22. One state derivative and one rate derivative together cost at most \((2+2.22)e^3\) per entry, counting the two powers of the rate. The bracket \(\chi\pm2-T\) has modulus below 3.5, with rate derivative below 2. The prefactors \(\alpha^{-2},-e^{-4\alpha}\alpha^{-2}\) and their derivatives cost 1.13 and 2.4 as in InfinityCheck114. These bounds together with \(|\alpha_1|<2\) give less than \(10^6\eta\) even summed over both blocks and both state columns. The first rows are polynomial in the states. The state map from the critical coordinates costs at most 10 in constant degree by the .27 absolute sum for \(f_{60}\) and the differentiated time equation. The derivative variation in the jet costs at most \(10/.001\) times the weighted first time coordinate by Cauchy, so 20 suffices on the small ball.

The total mesh force costs at most \(3m^{5/2}10^6\eta_m\le8.49\cdot10^{-27}\). Its feedback after the state conversion and the critical inverse has Lipschitz constant less than \(1/4\) even using \(20\cdot10^5\) for the latter product. Thus for two external forces the change in \(U_\eta\) is bounded by \(10^5/(1-1/4)\) times the change in \(G_\eta\). The triangular argument also proves uniqueness of all linear coefficients once the constant branch is fixed.

## 3. Terminal state and time coordinates, lines 51–62

For time \(Y+j+d\), the lower branch at zero solves \(u-\sigma_0\log u=Y+j+d\) with \(\Im u<-26\). The inequality in line 53 follows from \(|u|\le4r_j\). On \(m/2-2\le |j|\le2m+2\), \(27\le H\le60,\ |x|\le5\), use \(r_j\le1.01m\). In particular
\[
 |u|\ge m/2-7-2(\log(4.04m)+\pi)-.01>m/2.25.
\]
At \(|j|\ge m-2\) one has the stronger lower bound \(m/1.21\). The upper bound \(|u|<2.1m\) follows by the same log estimate and the bound on \(H\). These inequalities hold at 5000 and improve with \(m\) after division by \(m\).

The time equation is
\(\log(1+hu)/h+\sigma\log((1+hu)/u)\), with its logs continued locally. At fixed \(u\) its linear coefficient is \(-u^2/2+\sigma_0u-\sigma_1\log u\). Therefore \(|u_1|<10m^2\) and \(|t_1|<30\sqrt m\) at fixed time by \(|\sigma_1|<2,\ |1-\sigma_0/u|>.99\) here. For varying time add \(\partial_Y t\,d_1\), with \(|\partial_Yt|\le2r_j^{-3/2}\). The last term occurs in both frames at constant mesh and cancels in the difference except for the spatial tail.

The two charts have the same critical coefficients through 60. Their constant difference is at most \((|t|/.23)^{61}\). The weighted cost at fixed time of the linear change, using \(|f'_{159}|<5\) on this small disk, is at most \((10^6+150\sqrt m)\eta\le10^6m\eta\). At the terminal position the force is bounded by
\[
 10^4 m^{3/2}\{(1.1/(.23\sqrt m))^{61}+10^6m\eta_m\}<2.83\cdot10^{-23}.
\]
The endpoint has \(r_m\le m\). Both terms decrease with \(m\). Even adding the allowed \(10^{-21}\) external force leaves room in the \(10^{-20}\) ball.

A fixed \(10^{-61}\) spatial bound would be insufficient after multiplication by arbitrarily large \(r_j^{3/2}\). Retain the decaying bound instead. Uniformly on the outer halves,
\[
 (1.01m)^{3/2}\{(1.5/(.23\sqrt m))^{61}+10^6m\eta_m\}<2.88\cdot10^{-27}.
\]
The derivative of the critical tail is less than \(10^{-55}\) on .023 by the .23 absolute sum, so multiplying by \(2r_j^{-3/2}\eta|d_1|\) adds a negligible term after weighting. These bounds apply also when a smaller jet weight is used and the input satisfies the same lifted bound.

For an explicit coordinate inverse, begin at the same time and fast coordinate in both charts. Vary the moving argument and the fast coordinate. At the real mesh value zero the critical derivative matrix \(M=[f'_{60},e_f]\) has \(\|M^{-1}\|\le3\cdot45=135\) by \(M^{-1}=L^{-1}C'_0\) and the small-state estimate. In the jet norm the argument differs from the constant critical one by at most \(30\sqrt m\,\eta+2r_j^{-3/2}(4\cdot10^{-15})<10^{-18}\). The second spatial derivative on .023 is below \(10^3\) by the absolute sums, and the linear mesh derivative of the first spatial derivative costs at most \(10^7\eta\). Even on an extra \(10^{-20}r_j^{-3/2}\) ball for argument and fast corrections, the derivative perturbation is below \(10^{-12}\). Preconditioning by \(M^{-1}\) gives a contraction there and inverse cost below 200. The same argument works in reverse. For the time recovery use
\[
 \partial_t Y=-2t^{-3}(1-\sigma/u)/(1+hu).
\]
The critical bound \(|t|\ge1/(2\sqrt{r_j})\) and the relative smallness of the weighted linear perturbation give cost below \(100r_j^{3/2}\), with the local log unchanged. The factor \(r_j^{3/2}\) cancels the decay just retained. In particular the final change of coordinates is the identity plus an error below \(10^{-20}\) in each scaled coordinate. For the Lipschitz estimate the input state derivative costs at most \(20r_j^{-3/2}\), followed by 200 and \(100r_j^{3/2}\), allowing a factor two for the two jet coefficients. The result is below \(10^6\). Combining with the force response above gives the stated bound \(10^{12}\Delta G_\eta\) on the extracted time.

## 4. Residual and left join, lines 66–80

Use the common smaller weight \(\eta_{2m}\). The signed flow at the adjacent argument satisfies the near-one equation for \(w\) in InfinityCheck114 Part 1. The logarithms agree at zero mesh and the time derivative is a unit, so equality extends to linear order. On the independent spatial disk \(|s|\le.2\), the ratio map has contraction constant below .09 and \(\|X_h(s)\|_\eta<.22\). Differentiating the ratio map at fixed \(w\), the factors \(D,\partial_hD\) cost at most 1.22 and 3 at zero. The direct \(h\)-derivative of the right side costs less than 2, including \(\operatorname{exprel}'(0)=1/2\). This gives the quoted \(100\eta\) bound for \(X_h-X_0\) with room. For a jet argument the change of its constant part must be included separately when comparing to a scalar matrix.

The residual is a holomorphic function of that independent spatial variable with values in the first-jet algebra. It has zero coefficients through degree 159 by the normalized chart identity. The \(10^5\) row bound on .2 and the ratio \(\|t\|_\eta/.2\le8/\sqrt m\) therefore give \(2\cdot10^5W,\ W=(8/\sqrt m)^{160}\), by the geometric tail. This argument uses the whole jet norm on the circle. A scalar estimate at zero mesh could not bound the derivative residual.

For the fast step, compare with the critical matrices at the constant current argument using the delayed time as base. The argument change is below \(10^{-18}\), and at the delayed argument its effect costs at most twice as much by the analytic shift on .2 evaluated inside .023. Use the additional \(100\eta\) shift bound, the two chart tails and derivatives, the Jacobian bound 45 and its Lipschitz constant 400 on the .1 state disk. Both matrices change by less than \(10^{-10}\). Perturbation of the inverse then changes 3 and \(1/6\) to at most 4 and \(1/5\). For the nonlinear remainder expand in the three **increments**, with jet-valued coefficients on the .01 polydisk. The derivative bound after preconditioning on the \(10^{-13}\) polydisk is at most
\[
 4\cdot10^7\cdot3\big((1-10^{-11})^{-4}-1\big)<.00481.
\]
The scaled orbit and coordinate corrections above put both the fast variables and the argument difference there. Consequently if \(x\) is the maximum of the current argument increment and fast norm and \(y\) is the delayed fast norm,
\[
 x\le 8\cdot10^5 W+y/5+.01\max(x,y)
 \quad\Longrightarrow\quad x\le 10^6W+y/4.
\]
The geometric sum is at most \(4\cdot10^6W/3\). The remaining terminal term is bounded by \(10^{-13}4^{-m/2+3}<10^{-13}W\), first at 5000 and then by logarithmic differentiation. Hence the outgoing fast norm is below \(2\cdot10^6W\).

At the right join the prescribed state lies on the unshifted moving chart. At the left join use the chart translated by the whole time jet \(D_m\). Only the first newly added equation sees the old fast error. Its cost is less than \(10^{11}W\) by the delayed derivative and the fixed fast vector. The translated chart has small scaled coordinates by the reverse coordinate estimate in Part 3. For identification with the externally forced solution one can also use constant state injectivity as in Part 6 and then triangular inversion. The total weighted force is below \(10^{14}m^{5/2}W\). This gives the comparison of line 76, including recovery of the time at the leftmost point. For equal lengths the comparison is tautological.

For a shifted origin compare both tracks in a common interval, for example \([-m-2,m+2]\) at the original origin for a shift by one or two. Align the characters first and extend each track on both sides as above. The factor two is harmless in the limit. This proves \(D_{-s}(Y+1)=D_s(Y)\) and period two. A sign change for an unprojected displacement is unnecessary. The same estimates on compact subsets give holomorphy of the limits in \(Y\). For the derivative one pays **one** factor \(\eta_{2m}^{-1}\), giving exponent \(5/2-80+4=-73.5\). At \(m=5000\) the full dyadic bound after multiplication by \(e^{39\pi}\) is less than \(1.09\cdot10^{-20}\), including \(1/(1-2^{-73.5})\). The bound \(10^{42}\) on the strip follows already from \(.001/\eta_{5000}=6.25\cdot10^{38}\) and this tail.

## 5. Identification at large fixed height, lines 84–88

Each intermediate height can be fixed first and the cuts then taken sufficiently large. The central frame bounds improve with height. The outer inequalities hold eventually, locally uniformly in height. One must compare **states at translated time** at the outgoing cut. Coordinates of the high corrected chart by themselves need not be the same as the degree-159 displacement.

Choose the fixed proportionality constant in \(L=\lfloor\alpha m\rfloor\) small enough at the outset of Section 537. On \(|h|\le b'/m\) the signed arguments at both cuts, with bounded time translations, are \(O(m^{-1/2})\). The disks can be chosen inside the disks of [TreeAudit111](TreeAudit111.md) Part 7, with \(b'/m\le\kappa/(L+3)\) and \(D|s|\sqrt{L+3}<1/2\) for the constants of [Identity-review105](Identity-review105.md) Part IV. The graph differs exponentially little from \(F_{\le L+3}\). Its terms from 160 onwards have successive **majorant** ratios below \(1/2\), hence sum to \(O(m^{-80})\). This gives \(O(m^{-79})\) for the derivative by Cauchy on a smaller mesh disk, also with the translated argument varying holomorphically. At the outgoing cut the fast variable is exponentially small by Section 537, with the same conclusion after one differentiation. The exact flow translation in that section places the corrected graph at time \(Y-m+T_{m,+}\).

The incoming difference costs \(O(m^{3/2-80})\) as weighted forcing. The constant solutions are in the same small state neighborhood at sufficiently large fixed height, by [Local112](Local112.md) and the bounds on the critical chart and fast coordinate. The local inverse identifies the solutions with the same right state and equation errors one step at a time. The linear coefficient follows from invertibility of the current derivative. The output time inversion on a bounded translated neighborhood has cost \(O(m^{3/2})\) as above, using continuation of the same log. In particular the two time coordinates of the same outgoing state differ by \(O(m^{3/2-80})\) in the weighted norm, including the exponentially small fast remainder. Equivalently, apply the local chart inverse around the high translated argument and use that the two small time shifts are in the injective branch there. Even after removing \(\eta_m\) the error tends to zero. Thus the Section 538 coefficient limits agree with the fixed-degree calculation. Moving the projection between heights uses the periodic analytic **limit** on a rectangle, so no bound on a vertical side of a nonperiodic finite return is needed.

## 6. Program and projection, lines 92–108

* Lines 13–31 of the program recompute the implicit equation after the midpoint proposals. The residual at the constant gives a root distance below \(2\cdot10^{-168}\) by the log contraction. Perturbing the derivative equation costs at most \(10^5\) times that distance using \(|u_0|>4500,\ |u_0|<10^4,\ |u_1|<10^9\) and the displayed time derivatives in Part 3. The coefficient of \(u_1\) has inverse below two. Both errors fit in \(10^{-145}\). The linear root coefficient cannot be a trimmed zero here, since the term \(-u_0^2/2\) dominates all the other fixed-time terms, including the tested displacement coefficient. The square root avoids its cut in the tested lower half-plane.
* Lines 32–62 check both state rows at every proposal and the distance of each constant state from the critical chart. The unnormalized second row residual is multiplied by less than 2 in the weighted norm. The scalar critical residual below \(10^{-64}\) changes the reference state by less than \(10^{-62}\). The critical current derivative has inverse at most \(3\cdot2.5=7.5\) by the \(Q\) frame, and the preconditioned variation on the \(10^{-12}\) neighborhood is below \(7.5\cdot10^{-6}\). This proves injectivity by integrating on segments. Include the input recentering in the first force before induction. The other states then have precisely the delayed input required by the preceding step. This argument verifies the branch without a convergence assumption on the proposal loops.
* Lines 63–72 check the translated endpoint in both components, even though the proposal uses one. The final equation error of this chart comparison is a **state** error. The two-factor estimate for time conversion is \(10^6 r_{-m}^{3/2}\), applied once. In the track the \(10^4\) residuals and the recentered right endpoint give force below \(4\cdot10^{-122}\), since \(r_j<2600\) and the endpoint derivative costs at most 100. The time error is below \(10^{-108}\) after adding the final state comparison. Multiplication by \(e^{39\pi}/\eta_{5000}\) costs less than \(1.02\cdot10^{-13}\) in the resulting linear coefficient.
* Lines 73–92 use the degree-159 factory at \(K=1\). The raw cap is 172, the auxiliary multiplier has 85 slots, and losing 79 slots leaves more than two. The extra division for the position uses the independent untruncated gauge inputs. The six sites cover \([0,2)\) with weight \(1/6\). For Fourier modes \(e^{-i\pi kY}\), the retained modes have \(k=1+6l\). Bounding the positive tail from height 27 and the negative tail from height 60 gives less than \(4.02\cdot10^{-20}\) after amplification. This bound includes modes of negative index. Neither the dyadic tail nor the alias bound accounts for the internal finite residuals, which were charged separately.
* Lines 93–107 inflate both complex coefficients before conjugation and ratio formation. The projected linear coefficient is nonzero by the check in line 92. The stationary gauge is \(2(\log(\ell/\ell_0)+b\log(h/\epsilon)-\mathcal H)/h\). The \(B_1,B_2\) errors give at most \(2\cdot10^{-96}(2^{24}+1)\) in either of its first two coefficients. The linear coefficient of the trial position can also be checked directly in the factory. The common \(10^{-11}\) inflation dominates these errors. The vector called adj in the code represents \(1/h-1/\epsilon\) through first order. The negative formula uses its positive multiple by \(A\), and the positive formula its negative multiple. The transcript [slope114.log](../computations/slope114.log) gives \(-29.2513877\) with radius below \(8\cdot10^{-8}\) for the negative ratio.

One implementation check concerns series that trim trailing exact zeros. An independent run of the initial chart factory at \(K=1\) with each of \(L=9,159\) returned two retained coefficients of the position, \(1.821343053\) within \(4.80\cdot10^{-10}\) and \(-0.2762384300\) within \(2.46\cdot10^{-11}\). Thus the loop over stored position coefficients in line 97 really does inflate both. The projected coefficient and the two endpoint roots were treated separately above.

The audit supports Theorem 142 as a statement about a local asymptotic coefficient. There is no bound here on the sum of the remaining terms at index 233 or 234. Such a bound or a direct physical certificate is needed to decide onset.

