# Finite contour inversion and the exact disk

This audit refers to the equation numbers in Trees110, the two accompanying geometric notes and manuscript Sections 517 and 520–528. I found no counterexample to Theorem 129 under the inherited hypotheses. Sections 1–6 below give the detailed checks. The final part treats a separate proposed argument beyond the disk theorem.

## 1. Correction equations and normalization

Use exactly the determinant normalization in Chart110. For a delayed input at \(X(s)=-\Phi_1 s\), first write \(z=\Phi_d s\). The time in the delayed chart enters through \(X(z)\), since the generator is odd. Factoring the chart defect twice by \(V\) and using the determinant normalization once leaves an analytic slow correction \(V(s)G\) and fast remainder \(J\). At \(s=0\) the second component is \(r(h)e^{-h} b\), at \(s=h=0\) it is \(r_0 b\) for all sufficiently small corrections. Consequently every Taylor coefficient of \(J\) in the corrections is uniformly small on a smaller bidisk as \(s,h\to0\). The analyticity is crucial. A pointwise upper bound only on real \(s,h\) would not suffice.

The wording on arbitrary analytic rescaling in Trees110 Part 1 deserves care. A replacement \(e(s)\mapsto u(s)e(s)\) with \(u\) a unit keeps the weak estimates of that part. At a cycle root it changes the transverse factor to \(r(h)X'(s)^2u(-s)/u(s)\). For \(u=1+s\) the change is linear in the root. Thus it does not in general preserve the stronger formula in Chart110 or the displayed bound of Theorem 131. Keeping the stated determinant gauge avoids this issue altogether.

## 2. Signed finite kernel

The even integrand simplifies to
\[
 \frac{g_+(v)}{V(v)}=\frac{G_0(v)-G_0(-v)}2,\qquad g=VG_0 .
\]
The right side continues through all roots with norm at most the source bound, without a loss as the roots coalesce. It is odd. Hence the primitive based at zero is even, including on a nonradial symmetric domain, by change of path \(v\mapsto-v\). The difference of the two primitives is exactly \(\int_a^{a+1} f_+(w)\,dw\), since the flow derivative cancels the denominator. This equality extends at the roots.

Let \(L_\chi\) be the two left ray integrals with their indicated orientations. On the translated rays parity gives \(f_\chi(w;X(s))=\chi f_\chi(w+1;s)\). Multiplication by \(H_\chi^\pm(w+1)=\chi H_\chi^\pm(w)\) accounts for both signs. Thus the outer boundary integral is
\[
 \sum_\chi\{L_\chi(s)-L_\chi(X(s))\}+\mathrm{caps}.
\]
For the unmodified kernels its only pole is at the integer one, strictly inside the full contour for \(T>0\). The total residue is \(\sum_\chi\chi f_\chi(1)=g(X(s))\). For the constant modifications close the upper half by the segment \(a\to a+1\) and the lower half by its reverse. Each closing segment gives \(+\frac12\int_a^{a+1} f_+(w)\,dw\). The outer modifications therefore contribute the negative of the whole integral. This checks (3), including the cap signs. The phrase “extra interior segment” in Trees110 refers to the closing segments. Splitting the pole itself between half-contours would need a separate boundary convention.

The kernels are uniformly bounded on the ray portions \(0\le t\le1\) by compactness and \(a=1/2\). Beyond one, geometric series give decay exponents \(2\pi\sin\theta\) and \(\pi\sin\theta\). The same bounds hold on the caps because their imaginary parts are constant. An estimate of absolute cap integrals as \(T\to0\) could fail. Throughout the cutoff argument the direct estimates apply before \(T=1\).

## 3. Where each integrand is defined

For an individual source, hold every child length and parity fixed. Its obstacle is built first, including the unit to each child. The source is holomorphic on the associated full spatial fiber. For a ray point, a cap point or an interior contour point \(w=a+t e^{\pm i\theta}+x\), \(0\le x\le1\), add a single edge of time \(w\). This costs at most \(a+T+1\) and satisfies the same tilt. The seed lies in every resulting parent domain for the uses of the identity. There is no need to place every possible \(w\) in one larger tree. Such a union could double the diameter.

For the translated expression, continuously deform the straight path from zero to \(w+1\) into the path through \(v\), \(0\le v\le1\), for \(w\) on the original rays. Each path has length at most \(1+|w|\), and each piece has the required tilt. Successive use of the domain lemma ensures continuation along every path. The analytic flow has the same endpoint by uniqueness under this homotopy. Continuity on straight segments also gives the required single-valued holomorphy in the time variable over the region, with small open extensions by local existence and compactness. Remaining primitives already use entire source fibers. A primitive path to zero chosen for one value of \(w\) can be held locally fixed apart from a short endpoint segment. This proves the required joint holomorphy without differentiating a selected geometric path.

In Geometry110 the intermediate hull \(K_v\) can extend beyond \(K\), but its translate \(vd+K_v\) is contained in \(K\). Its difference vectors are consequently allowed even in the directional argument. The escape curve estimate follows from the lower Lipschitz inequality, the uniform diameter estimate and nearest-point projection. With \(m=1/2\) in Geometry110 (6) it gives length \(O(|s|)\) in the lifted coordinate. This is exactly the primitive cost needed here. If both arms were vertical the fixed positive clearance \(\eta<\cos\theta\) would be unavailable. The limit of tilted estimates is taken only after establishing each analytic domain separately.

## 4. Independent nonlinear budget calculation

Let \(c_e=1\) for the disk and \(c_e=\gamma\) for the rectangle. Set \(u_\theta=1\) or \(\sin\theta+\gamma\cos\theta\), respectively. Write \(W_d,W_b\) for the sums of the positive weighted bounds on individual time and fast trees through the previous height. For a source of bidegree \(i,j\), the ordered slot sum is bounded by
\[
 C\,B^{i+j}(e^{\lambda c_e}W_d)^i(e^{\lambda c_e}W_b)^j .
\]
The factor \(C\) is small for \(J\). For \(G\) it is multiplied by an output cost bounded by
\[
 C'\left(R^{-3/2}
  + e^{\lambda c_e a}R^{-1/2}
  +\frac{ e^{\lambda c_e a}R^{-3/2}}{\pi\sin\theta-\lambda u_\theta}\right).
\]
Here the third summand already includes both rays and parities after increasing \(C'\). The second summand is the bound on the integrand of Part 2 integrated along the preceding path. Each child shift is charged once. No coefficient multinomial is omitted, since a power is expanded into ordered slots before the positive majorant is multiplied. The separated fast term contributes \(r_0e^{\lambda c_e}W_b\). Summing the geometric series in \(i,j\) gives Trees110 (4) with the appropriate edge cost.

One can avoid measurability of suprema on moving fibers by defining the individual bounds recursively from these inequalities, integrating only explicit kernel majorants. The weight is placed on the cost label even if geometric length is strictly smaller. Choose the desired small majorant before increasing \(R\), since \(r_0e^{\lambda c_e}<1\) and the remaining numerator tends to zero. The source sum without the small output cost is finite as well. Tonelli for the positive bounds and absolute convergence justify regrouping. No convergence of all the evaluated trees on a common punctured mesh domain has been assumed.

For a cut at \(m\) and a source of child cost \(l_0\), put \(L=m-l_0\). In the full right side evaluated on the finite sums, children can each have cost at most \(m\), while the product may have arbitrarily high total cost. If \(l_0>m\), estimate them individually at the delayed site. For a positive seed all these individual evaluations are allowed. The weighted source sum gives an unweighted bound \(C e^{-\lambda m}\) after summing those products. For \(l_0\le m\) all individual children are included. The fast row and the local term are then exact. If \(L\ge c_e a+u_\theta\) use (3) at \(T=(L-c_e a)/u_\theta\) with exactly the same cut in both evaluations. The residue costs \(C e^{-\lambda L}\) times the source bound. Otherwise the local term, any included primitive and the available initial ray segment satisfy the same estimate by a fixed factor. Integrating these bounds gives the claimed exponential residual. The argument never forms a common source domain for products above budget.

Reserve a bounded extra charge for the translated edges. On \(|s|<c/\sqrt{m+C_0}\) every retained tree, extra edge and separately evaluated oversized product is defined because each individual obstacle lies in \(|u|<C(m+C_0)\). Every output vanishes at zero by induction, using the fast row at zero, and the step residual does too. Schwarz on this disk gives the factor in Trees110 (6). When applied farther away the unweighted pointwise estimate is used at the admissible physical sites.

## 5. Identifying the physical coefficients

For \(h>0\), \(s=e^{-hY/2}/\sqrt U\) up to character, \(|U|\asymp(1-e^{-hx})/h\) with \(x=\Re Y\). Thus \(|V|\le C x^{-3/2}\), by using \(h x\le1\) first and boundedness of \(z^{3/2}e^{-z/2}\) afterwards. This also gives \(\sum |s_j|=O(h^{-1/2})\) by a square-root sum followed by a geometric tail. The seed bound \(\Re Y>R+1\) is available by increasing the fixed starting location. In \(1+h s^{-2}\) the real exponent receives the additional factor involving \(\log|U|\) with \(\sigma(h)>0\). These sites avoid every admitted obstacle without choosing a global logarithm.

The correction derivative product in the max norm is at most \(\exp(C\sum |V|)\), uniformly bounded. Taking the seed far enough right keeps the entire comparison in the local coordinate bidisk. At infinity the physical solution has the exact common linear term and \(O_h(|s|^2)\) discrepancy from the reference state by Regular105 Part 3. The inverse divides this by \(|V|\asymp_h |s|\) there. At zero mesh the critical solution has the same prefix through at least degree four, giving \(o(|s|^3)\). Thus both correction coordinates tend to zero in both cases. The terminal error is taken to zero with \(h>0\) fixed. Only afterwards do we set \(m=\lfloor c/h\rfloor\) and send \(h\to0\). This avoids any uniform lower bound on \(|V|/|s|\) as \(h\to0\).

The resulting discrepancy \(O(e^{-\lambda m}\sqrt{m+C_0}/\sqrt h)\) goes through the regular inverse chain. To apply the stationary solve on a full shrinking disk, first split the summable seed increments at a fixed index, then send the disk radius to zero. The limit of the finite part at zero agrees in the limit of the split with the selected critical seed by the positive comparison. This gives uniform proximity on the entire disk without decreasing its limiting numerator. Cauchy on a slightly larger spatial disk gives the derivative bounds in the stationary equations. The inverse needed here is the simultaneous stationary inverse with nonzero determinant. Extraction of a simple solution of the original state equation at the fold would fail.

For fixed order \(N\), the coefficientwise Cauchy tail in the first \(m\) increments costs \(O_N(h^N)\) on \(h\sim c/m\) strictly inside the disks. The exponentially small tail of omitted coefficients times a fixed polynomial has the same bound. This identifies all coefficient limits. Changing the mesh by its analytic tangent-to-identity map preserves the lower disk estimate with arbitrarily small strict losses. Summation of the derivative Borel contour increments proves the claimed disk by exhaustion. The opposite inequality uses the independent junction result.

## 6. Directional refinement

The quantity \(|\Im(\nu w)|\) is bounded by \(qN(w)\) with \(q\) and \(N\) as in Directions110, including both choices of the sign of \(\Im\nu\). Along the tree each difference of positions is a path, so total charge bounds that norm. Add the collar by the Euclidean estimate \(2\eta m+O(1)\). The bound on the projection of a difference persists under convexification, since the difference set is the convex hull of pairwise differences. Take \(C_0\) large after \(R\). The thin added collar of width \(\tau(m+C_0)\) is harmless if \(2\tau\) is strictly inside the remaining margin. This yields uniform lower bounds for each nonzero exponential period by projecting \(w-2\pi i n/h\) onto \(\Im(\nu\,\cdot)\). Near \(h=0\) use the small round disk as in Directions110. The uniform estimates are valid for fixed \(m\) on every smaller tree in the entire sum. Alternatively, the scaled mesh domains are nested by star-shapedness.

On the circular boundary of the large disk \(\Re(\nu/v)=\beta\), and on the exposed small arc \(\Re(\nu/v)\le\beta\). This latter sign is essential. Integrating in the \(h\) variable for the physical mesh introduces the bounded analytic multiplier from Jump109 Part 2. The strict margin on \([0,T\nu]\) gives a convex open neighborhood of that segment by intersection of the corresponding strict support bounds with a smaller common slack. Each pair of such neighborhoods intersects in a convex set containing zero. Hence the germs glue. This establishes the rectangle with the claimed open boundaries. It provides no bound on growth at its real sides.


# Additional research argument for the two leading singularities

This part is independent of the audit of Theorem 129. It assumes the fixed-chart, strip, stationary and mean-normalization conclusions of Passage109 and Negative110, subject to their separate reviews. The aim is to supply the missing uniform estimates in Beyond110. The proof is proposed for further checking. In particular, agreement to fixed algebraic order in Negative110 (N6) alone does not imply the estimates below.

## 7. Growing weighted jets in a fixed gauge

Keep a fixed corrected chart as in Chart110 with \(K\ge60\). Let \(\mathcal F\) be the exact double formal series for the state, and \(\mathcal D=(d^{\rm for},b^{\rm for})\) the normalized corrections of Negative110 Part 3. Give \(s,h\) weights \(1,2\). Write \(D_L=(d_L,b_L)\) for the polynomial of weighted degree at most \(L\) obtained from \(\mathcal D\). The following conclusions hold with some fixed \(a,b,c>0\) for large \(L\), on
\[
             |s|\le a/\sqrt L,\qquad |h|\le b/L.
\]
All assertions allow smaller fixed radii. Write \(T_s\) for the map in (N2) and \(Z\) for the fixed normalized state.

* \(D_L=O(L^{1-K/2})\), and its first \(s\) derivative is \(O(L^{3/2-K/2})\).
* The normalized residual satisfies
\[
       |T_s(D_L(X(s)))-D_L(s)|\le C|V(s)| e^{-cL}.                 \tag{A}
\]
* The graph \(Z(s,D_L(s))\) differs from \(F_{\le L+3}(s,h)\), the state chart truncated in \(s\) at \(L+3\), by \(O(e^{-cL})\).
* The change in \(D_L\) on increasing \(L\) by one is \(O(e^{-cL})\) on the later disk.

Here and below all constants can be reduced to retain finitely many strictly nested disks. Constants \(a,b\) are only required to be positive. We can arrange \(a^2\ll b\).

To prove these facts begin with \(|h|=b_0/L\), \(|s|\le a_0/\sqrt L\), where \(a_0^2<b_0/4\) and \(a_0,b_0\) are small enough for Regular105 Part 2 at degree \(L+3\). The notation \(a_0\) here is a local radius only. Form
\[
           Q_L(s,h)=\frac{F_{\le L+3}(s,h)-\varphi(s,h)}{V(s,h)}
\]
on this torus in \(h\), with the removable value at \(s=0\). The fixed prefix and geometric majorant give \(|Q_L|\le C L|s|^K\). Do not assert holomorphy inside that \(h\) circle. Instead take the nonnegative Laurent projection
\[
           Q_L^+(s,h)=\frac1{2\pi i}\int_{|v|=b_0/L}
                         \frac{Q_L(s,v)}{v-h}\,dv .
\]
It obeys the same bound up to a fixed factor for \(|h|\le b_0/(2L)\). Its weighted jet through \(L\) is exactly the formal quotient \((\mathcal F-\varphi)/V\) through that order. Indeed \(1/(v+s^2)=\sum_{j\ge0}(-s^2)^j v^{-j-1}\) on this circle. At every fixed \(s\) degree through \(L\), the quotient uses only the numerator through degree \(L+1\) in \(s\), with a finite number of negative Laurent powers before cancellation. The formal identity \(\mathcal F-\varphi\in s^{K+1}(s^2+h)\mathbb C[[s,h]]^2\) identifies the resulting Laurent coefficients uniquely, by expanding first in \(s\) over the Laurent field in \(h\). This argument never evaluates an infinite state chart on the torus.

Apply the analytic inverse of \((Z(s,d,b)-\varphi(s))/V(s)\) to \(Q_L^+\). Its value at zero input is zero and its derivative is uniformly bounded by Chart110. The output has the formal normalized jet through \(L\). On a smaller polydisk expand it under \((s,h)\mapsto(ts,t^2h)\), using a fixed circle \(|t|>1\). Truncating at degree \(L\) gives \(D_L\) with the first bound above, and Cauchy gives its derivative. The same coefficient estimate applied at degree \(L+1\) bounds the change of successive polynomials. The graph and \(F_{\le L+3}\) are bounded there and their difference vanishes through weighted degree \(L\), so the same one-variable Schwarz estimate proves the third assertion.

The residual in (A) is holomorphic and bounded on a smaller polydisk since \(X(s)=-s(1+O(|h|+|s|^2))\) there. Its weighted order is at least \(L+1\), by the formal equation. It vanishes at \(s=0\) and \(s=\pm q\), \(q^2=-h\), for all small \(h\). To check this last assertion, the formal fast corrections at the two cycle roots are interchanged by multiplication by factors whose product has constant \(r_0^2\ne1\), so they vanish. The formal time values agree. Substitution on this cycle sends each weight to exactly the same ordinary degree in \(q\), hence both properties persist in the weighted polynomial. By analytic division the residual divided by \(V\) is holomorphic throughout a smaller polydisk. More explicitly divide first by \(s\), then by \(h+s^2\) where the latter vanishes, using \(h+s^2\) as a local coordinate, and elsewhere use the quotient directly. The weighted order of the quotient is at least \(L-2\). On a distinguished boundary \(|h|=b_1/L,\ |s|=a_1/\sqrt L,\ a_1^2<b_1/2\), the quotient costs at most \(C L^{3/2}\). The maximum principle and a final weighted Schwarz estimate prove (A).

On the interior half-period of (N5), choose \(L|h|\le b_p\) small enough on the fixed left sector that every site lies in the inner disks. At the right end \(D_L\) has time \(d_L(q,h)\) independent of the sign and zero fast correction. At left infinity it vanishes. By (A), \(\sum|V|=O_p(\sqrt{|h|})\) and the fixed bidisk return products, the solution with input time \(d_L(q,h)\) has left mean \(O_p(e^{-cL})\). The inverse derivative bound on the zero-mean equation therefore gives
\[
                  \delta(h)=d_L(q,h)+O_p(e^{-cL}).               \tag{B}
\]
This proves exponential calibration at the cycle in the very same time coordinate as (N2). It avoids estimating an eigenvector normalization changing with \(L\).

## 8. Passage across a long central block

Here is an exact way to transport the calibrated graph at a nonzero displacement. Write its local coordinates as
\[
 (d,b)=\big(\tau+d_L(\Phi_\tau s),\ B+b_L(\Phi_\tau s)\big).         \tag{C}
\]
We use \(\tau\) for a small time in this part only. The first equation has derivative \(1+d_L'(\Phi_\tau s)V(\Phi_\tau s)\) in that time, uniformly close to one on the tails. The coordinates are invertible there on smaller fixed correction disks. For the map from the delayed site to the current one, with input \(\tau,B\) and output \(\tau',B'\), one has
\[
 |\tau'-\tau|\le C|V(s)|(|B|+e^{-cL}),\qquad
 |B'|\le r |B|+C |V(s)| e^{-cL},\qquad 0<r<1.                       \tag{D}
\]
Indeed translation by \(\tau\) adds exactly \(\tau\) to the base time of the state and leaves the scaled transverse coordinate unchanged, by the flow law. In particular
\[
 T_s(\tau+d,b)=(\tau,0)+T_{\Phi_\tau s}(d,b)
\]
as germs, first off the roots by local inversion and then by holomorphy. Also \(\Phi_\tau X=X\Phi_\tau\) and \(V(\Phi_\tau s)=\Phi_\tau'(s)V(s)\). Thus (A) and the derivative bound of (N2) give the first inequality after solving for the time. In the second, adjusting the time changes the subtracted \(b_L\) by at most \(C\sup|b_L'||V|\,|\tau'-\tau|\), which preserves a strict fast contraction. For a one-sided tail ending at infinity take limits of the finite estimates. A block of length at least a fixed multiple of \(L\) makes the final fast correction exponentially small even if the entering fast correction is merely bounded in the small disk. Once the fast correction is exponentially small, the remaining change of time is \(O(e^{-c'L})\) on any portion with bounded \(\sum|V|\).

Choose \(H\) large and fixed. In the positive construction the upper observation edge can be lowered from \(\Im\tau_{\rm per}-27\) to \(\Im\tau_{\rm per}-H\), where \(\tau_{\rm per}=2\pi i/h\). This only changes fixed Fourier constants. On the central lines take
\[
 w=x\pm iH,\qquad -4\le x\le6,\qquad j=-n,\ldots,n,\qquad
 |h|\le b_2/n,\qquad L=\lfloor\alpha n\rfloor,\quad 0<\alpha<1 .
\]
Allow bounded small complex enlargements of the lines. At \(w+j\) use sign \(\chi(-1)^j\) and the logarithm obtained from the corresponding critical upper or lower line. One may take the local formula (N3) near this critical line. The formula (N4) with the matching log gives the identical coordinate. For small \(b_2\),
\[
 u_{0,j}=(e^{a(w+j)}-1)/h=(w+j)(1+O(b_2))
\]
for large \(n\), with \(a=h/(1+h\sigma)\). Select the log as the critical log of \(w+j\) plus the small log of the quotient. In a disk of radius \(C\log(2|w+j|)\) around \(u_{0,j}\), continue that log locally. The right side of (N3) differs from \(u_{0,j}\) by \(O(\log(2|w+j|))\) and has derivative \(O(1/|w+j|)\) on this disk. Choosing \(H\) sufficiently large makes the fixed point holomorphic, with \(|s_j|\asymp |w+j|^{-1/2}\), \(|V(s_j)|\le C|w+j|^{-3/2}\). No cut avoidance of the whole disk is needed. The unit shift follows either by the implicit flow along the line or by local continuation. The products of (N2) are bounded uniformly, with \(\sum |V|\le C/\sqrt H\).

Take \(\alpha\) small so that Part 7 and (C) apply whenever \(|j|\ge n/2-3\), also at shifts of bounded small modulus. Start the backward chain at \(j=n\) with \(D_L(s_n)\), apply (N2) through \(j=-n\), and take the outgoing time measured by (C). Call the answer \(U_{n,\chi}^{\pm}(w,h)\), with superscript the half-plane of \(w\). These functions are bounded and holomorphic in the stated domains. Changes of the incoming state in the original corrections propagate with a uniform Lipschitz constant. By (D) on the last half-block the outgoing transverse discrepancy in (C) is \(O(e^{-c_2 n})\).

For \(n+1\) first transport one extra step at the right. On the common right cut the change of initial data is exponentially small by (A) and the consecutive polynomial estimate in Part 7. It remains exponentially small at the common left cut. At that cut changing the graph costs the same order. Taking one extra left step also costs exponentially little in time, by (D) and the preceding fast estimate. Therefore
\[
   U_{n+1,\chi}^{\pm}-U_{n,\chi}^{\pm}=O(e^{-c_2 n})
                 \qquad (|h|\le b_2/(n+1)).                         \tag{E}
\]
By the same comparison with cuts shifted by one lattice site,
\(U_{n,-\chi}^{\pm}(w+1,h)-U_{n,\chi}^{\pm}(w,h)=O(e^{-c_2 n})\) on common line segments. At \(h=0\) the limits are the critical translations. Indeed the corrections of the critical orbit vanish at the right end and the graph there tends to zero. The uniform product compares down to the left cut, where the graph also tends to zero and the actual critical time tends to its left limit. Thus the holomorphic functions
\[
 C_n^\downarrow(h)=\tfrac12\int_{-iH}^{2-iH}U_{n,+}^-(w,h)e^{i\pi w}\,dw,
 \qquad
 C_n^\uparrow(h)=\tfrac12\int_{iH}^{2+iH}U_{n,+}^+(w,h)e^{-i\pi w}\,dw
\]
obey (E) and converge at zero to \(c_1,\overline{c_1}\), respectively. Shifting the interval by a bounded real amount makes only an exponentially small change by the almost-period relation. Replacing the character by minus changes the sign of the leading integral to the same accuracy.


## 9. Moving strips and a relative estimate

Fix each ray parameter \(p>0\) strictly inside the permitted range. Choose \(n=\lfloor b_3 y\rfloor\) with \(b_3>0\) small compared with \(b_2\) and \(1\). Decrease \(\alpha\) again if necessary before fixing the sequences in Part 8. It can depend on the two fixed rays. We use the central construction at the following three horizontal edges, each on the short probe interval of real length two.

| Observed time | Central argument | Central character | Incoming end on the right |
|---|---|---|---|
| \(d_\chi^m\) in Passage109 | \(Z=Y-2\pi i/h,\ \Im Z=-H\) | \(-\chi\) | Physical equilibrium germ |
| \(D_\chi\) in (N9) | \(Z=Y-Q',\ \Im Z=H\) | \(\chi\) | Calibrated cycle |
| \(S_\chi\) in (N9) | \(Z=Y,\ \Im Z=-H\) | \(\chi\) | Short probe itself |

Translate \(Z\) by an even integer to \(w\) with real part in \([0,2)\). The lattice labels relative to \(w\) then have exactly the characters in the table. In the first two cases the probe lies to the left of \(-n\) by a distance comparable to \(y\). In the third it lies to the right of \(n\) by such a distance. This follows from \(N/y\in(4.69,4.74)\) and the indicated periods. The central branches on \(|j|\le n\) agree with the respective spatial coordinates. For the negative right strip use (N3) after period subtraction with the upper log. There the approximate log of \((e^{aZ}-1)/a\) is the upper one and differs continuously from the upper log of \(Z\) by \(O(b_3)\), including after adding the small \(\log(a/h)\). For the two lower strips use (N4) in \(Z\). The lower log of \((1-e^{-h Z})/h\) differs by \(O(b_3)\) from the lower log of \(Z\), and \(\log u=hZ+\log U\) fits the local log of (N3) on this central block. The first strip contributes the sign from \(e^{-\pi i}\). These comparisons of logs use the half-plane estimates in Passage109 Part 1 and Negative110 Part 4, with the origin of the horizontal coordinate at the relevant return.

Outside this block on the tracks used in the table, the strip estimates give
\[
           |s|\le C_{p,b_3} y^{-1/2},\qquad
           \sum |V(s)|\le C_{p,b_3} y^{-1/2}.
\]
For the positive strip this follows from Passage109 Part 1 up to \(|Z|=2y\). Beyond that distance use \(|U|\asymp_p y\) and the exponential decrease of \(|s|\) to the right. For the negative strips use (N7) and the preceding generator estimates. These bounds also hold in bounded small translations. Thus the disks in Part 7 cover every needed site after decreasing \(\alpha\). In particular \(L|h|\le b_p\) in (B). The graph residual estimate applies without a lower bound on \(|V|\) at either limiting equilibrium.

At the probe itself, including bounded translations, the moving chart \(f_{m,h}(s)\) differs from \(Z(s,D_L(s))\) by \(O(e^{-c_3 y})\). To see this compare both to \(F_{\le L+3}\). Part 7 gives the graph comparison. The high chart of Section 479 is bounded on a larger circle in \(s\), with a strict ratio uniformly below one by Passage109 Part 4 or Negative110 Part 5. Its first \(L+3\) terms are the same. Cauchy's geometric tail gives the other comparison, since \(L\) is a fixed positive fraction of \(y\). This uses the large-degree estimate only at the probe. On this interval \(|V|\asymp y^{-3/2}\), so the loss in converting such a state error to local corrections is polynomial. Uniformity for translated positions follows from the strict ratio margin. Inverting the moving state chart also has at most that polynomial cost in time by its nonzero limiting linear column transverse to \(e_f\).

In the first row of the table the true input and the graph agree at right infinity. The fixed-chart solution there has limiting zero corrections by the common linear term and \(|V|\asymp_h |s|\) for fixed \(h\). Identification throughout that strip follows by continuation from the right. In particular one can construct the normalized solution by (N2) throughout the shortened strip, since the argument at imaginary clearance \(H\) bounds \(\sum|V|\) by \(C H^{-1/2}+o(1)\), with the constants allowed to depend on the ray. It agrees with the physical branch on the common bounded-height strip by right-end uniqueness. In the second row (B) supplies the input comparison. In the third the preceding high-chart estimate at the probe supplies it. In all three cases (A) and the bounded correction products give an exponentially small discrepancy on reaching the right cut, and hence on reaching the left cut in the original coordinates.

At the left cut the fast coordinate in (C) is exponentially small by Part 8. By (D) the time in (C) changes exponentially little on the remaining left track. In the first two rows this time at the probe differs from the moving chart time by an exponentially small quantity, applying the comparison for translated probes and the polynomial inverse bound. In the third the time in (C) tends to the ordinary fixed-chart time at left infinity because \(s\to0\) and \(D_L(0,h)=0\). Consequently each observed time in the table is \(U_{n,\chi'}^\pm(w,h)+O_p(e^{-c_4 y})\) for the indicated character \(\chi'\) and half-plane. The constant \(c_4>0\) can be very small.

The projection of the first harmonic over any length-two probe interval now gives the corresponding \(C_n^\downarrow\) or \(C_n^\uparrow\) with its indicated character, up to \(O_p(e^{-c_4 y})\). For a moving offset, split the interval at the even integer where the representative jumps and use the fixed integral on \([0,2]\), with the character change from Part 8 if necessary. The extraction factors \(e^{\pm i\pi w}\) cost the fixed constant \(e^{\pi H}\) at most. Only the **nonconstant** Fourier terms are replaced this way. For the mean one must retain the original exponentially sharper near-periodicity in (N8) and Passage109 (5), with \(\kappa>Ap\).

Write \(\epsilon_y=e^{-\pi W/2}\) on the negative side. The first harmonic errors on the middle line are \(O_p(\epsilon_y e^{-c_4 y})\), with higher harmonics \(O_p(\epsilon_y^2)\), and at bounded imaginary height the lower-edge first harmonic error for \(D\) is \(O_p(\epsilon_y^2 e^{-c_4 y})\). These estimates follow from the same geometric kernel expansions as (N10)–(N11). The sides and bottom estimates remain polynomial times \(e^{-\kappa y}\). Cauchy on fixed smaller observation disks gives the same estimates for spatial derivatives, since the approximating first harmonic has coefficient independent of the observation point. Repeating (N12)–(N13), with \(E=e^{-i\pi Q'}\), gives
\[
  \mu_\chi=i\pi C_n^\downarrow(h) C_n^\uparrow(h) E
                    +O_p(\epsilon_y^2 e^{-c_5 y}).
\]
Here \(c_5\) can be taken smaller than \(c_4,\pi^2p,\kappa-Ap\). The product of the two analytic amplitudes is crucial. Taking a modulus squared at nonzero complex \(h\) would not provide analytic approximants. On the positive side the bottom mean estimate of Passage109 is unchanged. The same first-harmonic extraction at fixed clearance \(H\) gives the positive edge with coefficient \(-\chi C_n^\downarrow\), again up to an exponentially small relative error. This explains why the possibly very small exponent \(c_4\) need not exceed \(Ap\).

Use the finite short stationary position \(\Omega_n^{\rm sh}(h)\) of Section 480 for the phase, with its fixed prefix included and \(n\) in place of \(m\). It is bounded holomorphic on a disk of radius \(b_4/n\), and consecutive differences are exponentially small on the smaller disk for a fixed \(b_4>0\). Indeed the same is true for the scalar proposals, and division by \(h\) costs \(O(n)\) by the maximum principle and the exact gauge. Take \(b_3<b_4/2\), and below all disk constants used for this purpose. The difference from \(\Omega_m^{\rm sh}\) at the moving ray is exponentially small by summing the Section 480 increments up to \(m\) on their own admissible disks, using \(c<c'<D\). The actual stationary position differs from the latter by \(O_p(e^{-Ap y})\) by the already obtained leading junctions at fixed \(p\). Thus for \(a_\pm=\pm A\) the normalized upper-ray jumps of Beyond110 differ by \(O_p(e^{-c_6y})\) from
\[
 \begin{aligned}
       U_{+,n}(h)&=-\tfrac12 C_n^\downarrow(h)e^{-i\pi\Omega_n^{\rm sh}(h)},\\
       U_{-,n}(h)&=\tfrac12 e^{A\sigma(h)}
             \big(C_n^\uparrow(h)e^{i\pi\Omega_n^{\rm sh}(h)}
                     +i\pi C_n^\downarrow(h)C_n^\uparrow(h)\big).
 \end{aligned}                                                    \tag{F}
\]
The stationary transport is the autonomous translation argument of Passage109 Part 6 and Negative110 Part 7. Its transverse errors retain the strict exponent \(\kappa>Ap\) before division by the leading exponential. Both sequences satisfy the shrinking-disk property (E), after reducing the constants. In particular this derivation uses the inherited estimates at the original slab and bottom, in addition to the new central estimates.

## 10. Consequences of the splice if verified

For each of (F) substitute \(h=z/y\) for its own fixed ray \(z\) and multiply by the analytic kernel multiplier in Jump109 Part 2. For \(t\) in a compact disk about the corresponding endpoint \(a\), the resulting bounded holomorphic approximants \(P_n(v,t)\), \(v=1/y\), satisfy
\[
       |P_{n+1}-P_n|\le C e^{-c n},\qquad |v|\le b/(n+1)
\]
for some \(b>b_3\). They approximate the true integrand amplitude \(P(y,t)\) with exponentially small error at \(n=\lfloor b_3 y\rfloor\). Take \(b_3\) strictly below half the radius constant from the beginning. Cauchy on the successive disks bounds degree \(j\) of each increment by \(C e^{-c n}((n+1)/b)^j\). These bounds sum to \(C' D^j j!\). The finite Taylor tails before order \(j\) on the first \(n\) increments cost at most \(C'D^j j! y^{-j}\) by the geometric remainder. For omitted increments each ratio \((k+1)/(by)\) is bounded below by a positive constant. Bounding the first \(j\) powers by \((C(k+1)/(by))^j\) and summing gives the same estimate. The exponentially small amplitude error has that estimate too. This proves uniform Gevrey-one control of \(P(y,t)\) with holomorphic coefficients \(p_j(t)\).

For completeness set \(B(u,t)=\sum_{j\ge1}p_j(t)u^{j-1}/(j-1)!\) on a small bidisk. For sufficiently small fixed \(\delta>0\),
\[
      P(y,t)=p_0(t)+\int_0^\delta e^{-uy}B(u,t)\,du+O(e^{-c_7 y}).
\]
Indeed truncate at \(\lfloor\zeta y\rfloor\) with \(\zeta>0\) sufficiently small relative to \(1/D\). The Gevrey remainder is then exponentially small. The series tail on \([0,\delta]\) is exponentially small by a strict geometric ratio. For the polynomial tail on \([\delta,\infty)\), pay \(e^{-\delta y/2}\) and bound the remaining moments by \((j-1)!(2/y)^j\), with \(\zeta\) decreased again. All estimates are locally uniform in \(t\).

Put \(\omega_*=(a-t)/z\) for this paragraph. The radial integral initially at \(\Re\omega_*>0\) is, up to its oriented scalar factor and an analytic germ,
\[
    p_0(t)E_1(Y\omega_*)+
         \int_0^\delta B(u,t)E_1(Y(\omega_*+u))\,du,\qquad
    E_1(v)=\int_1^\infty e^{-vr}\,dr/r .
\]
The error is holomorphic near \(a\) by exponentially dominated integration. Since \(E_1(v)+\log v\) is analytic there by differentiation at zero, the only additional local issue is \(\int_0^\delta B(u,t)\log(\omega_*+u)\,du\). Integrate by parts with primitive \(P_*(u)=\int_{-\omega_*}^u B(v,t)\,dv\). The quotient \(P_*(u)/(u+\omega_*)\) is analytic, and \(P_*(0)=O(\omega_*)\). Thus the expression is analytic plus an analytic coefficient times \(\log\omega_*\). Repeat for the reflected ray, choosing a common outward slit and matching the branches in the original inward wedge. The short-arc terms are already analytic there. The logarithmic coefficients at the points are the values \(\lambda_+,\lambda_-\) of the original junction calculations.

The rectangle and the two local slit expansions then give an annular enlargement of the disk cut along the outward real rays. The local continuations match by the identity theorem on the inward overlaps. Subtracting the constant multiples of the two logarithms leaves jumps \(O(x)\) at outward distance \(x\), whose coefficient contours cost \(O(A^{-k}/k^2)\) by integrating \(x(1+x/A)^{-k-1}\) over a fixed short interval. The outer arcs are exponentially smaller. Hence the proposed implication is
\[
      B_{k+1}=\frac{(k-1)!}{A^k}
                   \left[-\lambda_+-(-1)^k\lambda_-+O(k^{-1})\right].
\]
Under (N1) the stated bounds \(\rho_c>1.88\), \(\Im(\overline{c_1}e^{i\pi\omega})<-.07854\) and \(\pi|c_1|^2<.04\) give \(\lambda_->10^9\), while \(-\lambda_+<242\). The proposed law therefore implies \(\operatorname{sgn}B_n=(-1)^n\) for all sufficiently large \(n\), with no effective starting index here.

This prospective conclusion is stronger than the exact disk. Its status depends on both junction proofs and independent scrutiny of the new uniform estimates in Parts 7–10. The most sensitive checks are projection of the divided jet in Part 7, compatibility of the logarithms and moving cut with the incoming and outgoing graph in Part 9, and the distinction between the absolute rate \(\kappa\) and the relative rate \(c_4\). No computer formalization of this extension is asserted.

