# Theorem 251 and the primitive on the original collar

[Local126](../paper/Local126.tex) · [JetReview126](JetReview126.md) · [Independent scalar checks](../computations/physicalcheck127.py) · [Transcript](../computations/physicalcheck127.log)

## 1. Line audit of 251

I find no counterexample with the stipulated inputs. Retain the actual, normalized analytic charts of Sections 591 and 708–711, the identifications in Sections 538–540 and 560, and the common, preconditioned stationary branch of Sections 605–608 and 638–641. The stronger conclusion below additionally uses the recorded radius .01 estimate in [Gauge117](Gauge117.md), [its log](../computations/gauge117.log), and the identification of the actual jumps throughout the collar in Sections 718–719. The computations here use the certified data as premises. They do not redo the original nonlinear solves.

* **Local126 lines 4–16, 18–36 and JetReview126 Part 3 through the short chart.** The cutoff \(m=10^{130}n\) is even and \(2\rho_n<10^{-14}/(L+2)\). At fixed spatial argument, the derivative costs \(60/.25\) on the absolute sum at .25. Section 591 applies on the mesh circle .007 in \(\epsilon\), so the factor \(241(2/.007)\) includes the undifferentiated term and the full series remainder. The resulting constant is strictly below \(10^{55}\). On .2 the shifted radius stays below .22 and its change costs below \(10^{14}|\epsilon|\) by the fixed point comparison at the *same* argument. For clarity, use the relaxed state box 1.1 here rather than assuming .61 on the larger spatial disk. The .23 sums from jump125 cover both critical arguments. The normalized block derivatives cost below \(10^4\) there by the integral formula of MultiAudit115 with exponent at most 3.3, prefactors below 1.13 and brackets below 4.1. The critical derivative bound 134 and the rate changes still leave the entire change below \(10^{60}|\epsilon|\), strictly below \(10^{-75}\) at the endpoint. On the smaller disk for the inverse the .61 bounds apply. Schwarz applies to the residual difference by exact cancellation through 60. An argument-independent error at all sites would be inadequate.
* **Lines 38–44 and the long chart.** The ratio test passes even with \(L+2\). The extra spatial order absorbs the Schwarz constant. The end frame bound \(10^{3120}m^{-61/2}\) stays below \(10^{-400}\) even after multiplication by \(m^{5/2}\). Use the shrinking disks and long fast coordinate of JetReview126 Part 2. On the added negative sites the entire translated time is required. The factor \(10^{35}m^{5/2}\Delta_n\) is below \(10^{-11000-20n}\) already at \(n=1\), decreasing relatively since the next ratio costs at most \(2^{5/2}10^{-24}\). The comparison must be on the smaller disk.
* **Lines 49–63 and the interface.** The real large root exceeds \(.988j\) in modulus by the stated logarithm estimate at \(J=2450\), improving thereafter. Include the .005 relative change. With \(|s_j|\le1.02/\sqrt j\), the weighted exponent is \(-29\), giving \(1+J/28\) in the integral comparison. The weighted free sum is below \(10^{-76}\). Using \(5/(1-1.04/4)\) and the time factor 100 gives the stated displacement. Compare at one argument. The first omitted 61st degree needs .23, the 222nd can use .040. Cauchy variation of both tails at .021 on the mesh circle .007 is below \(10^{-120}\). The price three covers the terminal frame only, with no propagation through a product of individual regular inverses.
* **Lines 64–70.** One directional Cauchy estimate on radius .0005 bounds the added right defect by \(2\cdot10^{-58}(1.4\cdot10^{10})/.001\). The same bound holds after averaging. In finite square dimension the right defect gives an inverse of norm below \(1.5\cdot10^{10}\). Multiplying the unprecomposed derivative variation \(16(2\cdot10^9)10^{-36}/.001^2\) on the left by this inverse gives gain below \(10^{-8}\), and the initial step is below \(8\cdot10^{-38}\). Interchanging the two matrices would be unjustified.
* **Lines 72–85.** At each fixed degree take the growing cut first with a fixed sufficiently long spatial truncation as comparator. Position derivatives use a smaller position disk before implicit differentiation, as in JetReview126 Parts 2–3. The projection costs \(e^{68\pi}<10^{94}\). Even the product in the negative-end amplitude and the stationary inverse fit the budget for differences. Cauchy on \(\rho_{n+1}\), then \((n+1)^j\le j!e^{n+1}\), gives the claimed coefficient price. Division by \((j-1)!\) leaves a factor \(j\), absorbed with \(20^j\) in \(100^j\). The first unused index is \(j=15\), so the leading exponent is \(350+15\cdot138=2420\). Differentiating starts at \(4u^3\). For the density the first exponent is three, for its derivative two. With \(1000h_1=10^{-817}\), even \(10^{2440}(1000h_1)^2h_1=10^{-14}\). The long-arc bound of Section 719 applies past the revised short scale for the remote indices. The width conclusion retains the other hypotheses of the edge theorem.

## 2. Physical consequence

For each parity let \(\delta=2^{-235}\), \(P_3=\sum_{i=0}^3 q_i u^i\), \(G(u)=\int_0^u v^{10}q(v)\,dv\). Under the inputs above,
\[
  \sup_{|u|\le\delta}|q(u)-P_3(u)|<10^{20},
  \qquad
  6.3262\cdot10^{28}<q(u),\ \frac{11G(u)}{u^{11}}<6.3266\cdot10^{28}
       \quad(0\le u\le\delta).
\]
Both quantities lie between both limits, using the continuous value at zero. The disk assertion is for the analytic jump germ. The interval assertion uses its physical identification. In addition the slope assertion of 241 holds through \(10^{-110}\), \(5000<W<6000\) through that same point, and \(|W'|<10^6\) through \(10^{-170}\).

The proof uses three ranges of mesh orders. A single global factorial estimate is too costly at the first uncomputed coefficient. An analytic short chart of degree 221 and a finite sequence of intermediate lengths make that range accessible.

## 3. Lifting the short chart

Write \(r=2^{-24}, R=10^{-13}, h=-\log(1-\epsilon)\). On \(|\epsilon|\le .01\) the recorded Wiener bounds give \(|\sigma|<1.934\), \(\|\alpha-\alpha_0\|<.012443\). Removing the constant gives \(|\sigma-\sigma_0|\le200|\epsilon|\) and changes in rate and \(\chi=\tanh\alpha\) below \(3|\epsilon|\) on the smaller disks. The rate estimate uses positivity of the radius and the coefficient norm, not a coefficientwise analytic continuation of a jet.

Let \(U\) be the mesh polynomial through degree 14 of the **exact** \(F_{221}\). The checked absolute sums for \(U\) at weight \(r\) are below one on .23. At .15 the state and derivative cost below .6 and 5, their differences from \(F_{60}(\cdot,0)\) below \(10^{-7},10^{-6}\). On \(|\epsilon|\le R,\ |s|\le.155\), Section 591 gives
\[
 \|F_{221}-U\|\le .207(.155/.040)^{221}
        (R/.007)^{15}/(1-R/.007)<10^{-33}.
\]
The derivative costs below \(10^{-30}\) on .15. This controls the analytic extension beyond the retained mesh slots.

Use the ratio equation of MultiAudit115 Part 1,
\[
 w=1+(h+s^2)D_h(w)\operatorname{exprel}(hD_h(w)),\quad
 D_h=(1+\sigma\log w)/(1+h\sigma),\quad X=-s/\sqrt w .
\]
On \(|\epsilon|\le r, |s|\le.15\) it takes \(|w-1|\le.1\) inside .03 with derivative below .09 and \(|X|<.155\). For \(|s|\le.135,|\epsilon|\le R\), comparison at fixed \(w\) and division by \(1-.09\) give \(|X-X_0|<100R\). Thus the current and delayed perturbations of MultiAudit115 Part 2 are still below .0012 and .0004 using the bounds \(1200(1.2\cdot10^{-7})7+130(1.001\cdot10^{-6})\) and \(1200(1.6\cdot10^{-7})2\). The perturbed inverse costs at most \(3/(1-3(.0012))<4\), and the fast gain at most \((1/6+3(.0004))/(1-3(.0012))<.17\). On the auxiliary increment radius .01 the state costs less than .63 and the nonlinear Lipschitz bound below .005 holds on \(10^{-13}\) by the same three-variable Cauchy estimate.

For the full spatial defect, the mesh polynomial through degree 14 costs at most \(2\cdot10^5(5|s|)^{222}\) by Section 708 at the independent spatial radius .2. For its remainder, first evaluate the exact equations on \(U\), with the exact shift and parameters. On .15 at mesh radius \(r\) the resulting defect costs below \(10^5\) by the state sums and the 1.1 box above. Its mesh remainder at \(R\) costs at most \(10^5(R/r)^{15}/(1-R/r)\). Replacing \(U\) by the exact chart on this smaller mesh disk adds at most \(10^5\cdot10^{-33}\). The full remainder vanishes through spatial degree 221 because the exact defect and each retained mesh coefficient do. Apply Schwarz to their difference, **after** restoring the exact chart. A bound for the full defect is therefore
\[
 f(s)=2\cdot10^5(5|s|)^{222}+10^{-27}(|s|/.15)^{222}.
\]

## 4. The long charts

For \(D=10^{19}, V_j=100D^{j-1}\sqrt{j!}\) the exact spatial coefficients satisfy
\[
 |f_j(h)|_\infty\le V_j\quad (|h|\le\min(.001,.1/j)).
\]
For \(j\le641\) this follows from Section 591 since \(|1-e^{-h}|<.00101\) and \(.207(.040)^{-j}\le V_j\). For \(j\ge642\), take \(|h|=.1/j\). Now \(|\alpha-.957504|<.001\) by the .01 rate estimate. In the raw equations of GaugeReview116 the determinant at \(x=z^j,\ z=-e^{-h/2}\), is
\[
 d_0(1-z^{j-1})(1-e^{-4\alpha}z^{j+1}),\qquad
 d_0=2\chi(\alpha\cosh\alpha-\sinh\alpha)+(\chi^2-3)\alpha\sinh\alpha .
\]
The three factors have moduli above \(1,.04,.9\) respectively by interval substitution, the exponential remainder \(e^{.05}-1-.05\) subtracted from \(.05(641/642)\) in the odd case, and the rate bound. The even case has first normalized factor above one. The raw entries give adjugate row sums below \(10^3\), hence inverse below \(10^5\). The only possible interior zero is removable at zero by the fixed-order normalization.

On \(|s|=.01/\sqrt j\) the ratio map has derivative below .001, and comparison to \(w=e^h\) gives \(|w-e^h|\le1.24|s|^2\). Thus \(|X/s|^k\le e^{.051}<2\) for \(k\le j\). In the shifted linear term \(j-k\ge2\) by parity. Using \(k!/j!\le(e/j)^{j-k}\) gives normalized cost \(2v^2/(1-v)\), \(v=200/D\), and all lower shifted coefficients cost at most \(4V_i\). For the nonlinear term apply the square-root factorial convolution bound of Identity-review105 as in Gevrey125 Part 1. The raw coefficient bound \(10^6 8^p\) in state degree \(p\) follows from the quarter-radius state bidisk and \(p+1\le2^p\). The convolution ratio is \(8\cdot4\cdot400/D\). Including inversion the total bound relative to \(V_j\) is
\[
 10^{11}\left(2v^2/(1-v)+32(12800/D)/(1-12800/D)\right)<1.
\]
This finishes the induction by the maximum principle. The large reduction in \(D\) uses the separate finite chart for the first 641 degrees, so the large-degree inversion never needs a tiny resonance circle.

## 5. Three comparisons of finite returns

Use mesh disks \(\rho_m=10^{-6}/m\), with the smaller disk for any two lengths. Here is the entire sequence, including a chart change at unchanged length.

| Transition | Length and long chart before the transition | End error \(\Delta\) |
|---|---|---|
| Double the length, \(0\le i<157\) | \(m_i=10^7 2^i,\ F_{641}\) | \(10^{-1100}2^{-321i}\) |
| Change to \(F_{1002}\) | \(M=m_{157},\ F_{641}\) | \(10^{-3500}\) |
| Increase length by \(M\) and degree by two, \(n\ge1\) | \(m=Mn,\ F_L,\ L=2n+1000\) | \(10^{-4L}\) |

Here \(10^{54}<M<2\cdot10^{54}\). All mesh disks fit the spatial coefficient domains through \(L+2\) since \(2\rho_m(L+2)<.1\) on the last chain. The first two transitions use Section 591 for \(F_{641}\).

Use the time equation on the same strip \(|\Re Y|\le5,\ 56\le-\Im Y\le87\) and on \(|Y|\le3,\ j\ge2450\) for the incoming real trajectory. With \(R_j=\max(56,|Y+j|/2)\) or its real version with 50, the proof in MultiAudit115 Part 1 gives \(|s_j|\le1.005/\sqrt{R_j}\). Indeed on the .005 relative disk \(|hu|<.0001\), the derivative costs below .042 and the term \(200\rho_m(\log |u_0|+\pi)/|u_0|\) is below \(10^{-10}\). Translated times up to .01 are allowed. Continue the logarithm from the critical root even at the far negative end. At \(.9m-3\le |j|\le 2m+2\), on the smaller of the relevant disks, \(|s_j|\le1.1/\sqrt m\) by the logarithm bound in MultiAudit115. Neighboring weights \(R_j^{3/2}\) have ratio below 1.04.

The total free defect after weighting is bounded by
\[
 250\cdot56^{3/2}f(1.005/\sqrt{56})<10^{-27}.
\]
The normalized exponent is \(-109.5\), with at most 225 central sites and both tails bounded by \(2+224/108.5\). For the real corridor the stronger bound from Part 1 gives
\[
 J^{3/2}(1+J/108.5) f(1.02/\sqrt J)<10^{-180}.
\]
On \(3/\sqrt m\) the end chart change from \(F_{221}\) to \(F_{641}\) costs at most \(.207(3/(.040\sqrt m))^{222}\), below \(10^{-300}m^{-3}\). The extra change from 641 to \(L\) costs at most \(200D^{641}\sqrt{642!}(3/\sqrt m)^{642}\), below \(10^{-3000}m^{-3}\), by summing the geometric majorant. Cauchy on \(2/\sqrt m\) gives first and second derivative prices with factors \(\sqrt m,2m\). These changes are negligible even in the weighted end frame.

For the first chain, Schwarz from .038 for \(F_{641}\) gives end defect at most \(2\cdot10^5(2/(.038\sqrt m))^{642}<\Delta\), since the shifted argument stays within .040. For the middle comparison the change at either end is below \(100(2D\sqrt{1002/M})^{642}<\Delta\), and both defects also fit by the first and last estimates. On the last chain use \(1/(4D\sqrt L)\), double the shifted radius, sum the majorant with ratio at most one half, and apply Schwarz to the residual bounded by \(10^5\) there. The ratio \(8D\sqrt{(L+2)/m}<10^{-5}\) gives the last error in the table including the extra order and the two newly added coefficients. In all cases \(4^{-\lfloor m/20\rfloor}<\Delta\). For the bridge this uses the actual length \(M\).

For precision about the comparison, the short-coordinate solution with weighted forcing norm at most \(10^{-18}\) obeys \(x_j\le5E_j+|b_{j+1}|/4\) for the maximum of argument increment and physical fast coordinate. Here \(E_j\) is local forcing plus free defect. The weighted sum is at most \(5\sum R_j^{3/2} E_j/.74\) plus negligible inlet error by the preceding chart changes and frame inverse below \(10^8\). Time conversion costs at most \(100R_j^{3/2}\). Every partial sum stays inside the small increment bounds, and **unforced** total displacement including both frame changes is below \(10^{-23}\). On the final \(m/20\) steps use long coordinates on increments of radius \(\min(10^{-13},1/(4\sqrt m))\). The derivative differences above give the same relaxed recurrence by Gevrey125 Part 3. The weighted bounds put all actual increments inside that disk since the weights there exceed \((m/3)^{3/2}\). The final fast component is below \(10\Delta\) by the geometric recurrence. This proves the small fast error in precisely the chart used at the exit.

For dependence on forcing solve in the short chart throughout and convert at the exit. On the force ball the output displacement and real state are bounded by two. Cauchy along lines gives Lipschitz price \(10^{20}\) on the inner \(10^{-19}\) ball. Extend the shorter unforced segment by the incoming and fully translated outgoing charts at the added sites. The old fast error appears only at the first left join. The changed inlet, chart differences, and added defects cost below \(10^{10}\Delta\) per site by the block bounds above. In the same-length comparison just replace the inlet and convert the exit, the latter costing at most \(10^{12}m^{3/2}\Delta\) in time by the inverse and time derivative. No extension is required in that case. Thus the forced norm costs below \(10^{15}m^{5/2}\Delta\), leaving strict slack for the exit conversion, and the change in unforced displacement or incoming real state at the same position is bounded by
\[
 E=10^{35}m^{5/2}\Delta .
\]
Local inverse uniqueness and the continued logarithm fix the same branches throughout.

At \(J\) the transported real input is within \(10^{-67}\) of the unshifted short chart by the real sum above. At the same argument its distance in chart values to \(F_{641}\) is at most \(.207(.021/.040)^{222}<10^{-62}\) directly for all the mesh disks. With the original finite terminal error \(10^{-65}\), the row change after preconditioning costs less than \(10^{-58}\). The position stays below three on the .001 trial ball by Section 638 and the original trial bound. Thus the assembled inverse of Part 1 applies unchanged. Consecutive positions differ by at most \(10^{11}E\) using the averaged inverse, including the factor three.

Identification proceeds as in JetReview126 Part 2, lines 141–155. The last chain contains an even dyadic subsequence. At any fixed order \(k\), compare with a fixed truncation of degree \(2k+221\) on a common disk \(c_k/m\). At the ends the extra tail of the growing chart is \(O_k(m^{-k-111})\) by the ratio bound, so removing the mesh weight after both time charges still gives convergence to the same jets. The fixed real comparison uses InfinityCheck114 Parts 3–5 with \(p=k+110\). The critical input agrees by the uniform critical seed estimate, and the stationary zero is in the same inverse ball by Sections 607–608. Cauchy on a smaller position disk and implicit differentiation then identify every position coefficient. The two-site translation comparison identifies the periodic limiting displacement. Project at height 68, without asserting periodicity of the finite approximants.

## 6. Projection and coefficient accounting

Let \(c\) be the lower first harmonic and \(\bar c\) the coefficientwise conjugate series. Each finite projection is bounded by \(10^{71}\) using the \(10^{-23}\) displacement and \(e^{68\pi}<10^{94}\), its change by \(10^{94}E\). With \(a=1/\epsilon-1/h\) and \(h_e=h/\epsilon\), the amplitudes in JetReview126 Part 1 are
\[
 J_{-A}=\tfrac12h_e e^{A(\sigma-a)}\bar c(e^{i\pi Y}+i\pi c),
 \qquad J_A=-\tfrac12h_e e^{Aa}c e^{-i\pi Y}.
\]
Here \(A=2\pi^2<20\), \(|a-.5|<.001\) by the reciprocal series, \(|\sigma-a|<1.51\) since \(1.88<\sigma_0<2\). On each disk the amplitude costs below \(10^{300}\) and consecutive changes below \(10^{300}E\) by product differences. The same upper charges cover \(c,Y\). These are analytic approximants on varying disks, not a claim that the physical amplitudes converge as ordinary power series.

**All orders.** Start with the first member of the last chain. There \(\rho_{Mn}^{-1}<10^{61}n\), and \(E_n<10^{-3800-5n}\) since \(M<2\cdot10^{54}\) and \(n^{5/2}\le10^{3n}\). On the smaller disk use \((n+1)^j\le j!e^{n+1}\) and sum. For either sign,
\[
 |[\epsilon^j]J_{\pm A}|\le 10^{350+61j} j!,
 \qquad |q_{j-11}|\le 10^{350+63j}\quad(j\ge11)
\]
by Section 708 including the two imaginary parts, using \(2/\pi<1\).

**Moderate orders.** Start at \(m_0\), so the first Cauchy radius is \(R\). Through \(j=219\) the first chain has \(\sum E_i 2^{(i+1)j}<10^{-975}\) by the first term and geometric ratio at most \(2^{-99}\). The bridge has \(E<10^{-3299}\). Thus for \(0\le j\le219\),
\[
 |[\epsilon^j]J_{\pm A}|\le10^{301+13j}+10^{-2900+62j}.
\]
For a uniform estimate of the second term use \((n+1)^j\le j!e^{n+1}\) with \(j!\le219^{219}<10^{514}\). This gives less than \(10^{-2980+61j}\) for the last sum alone. The bridge costs below \(10^{-2999+61j}\).

**Low orders.** For \(0\le j\le29\) the same difference sums, omitting the initial approximant, show that \(c_j,Y_j\) differ from their initial analytic approximants by less than \(10^{-600}R^{-j}\). Adjust the first position by a polynomial of these differences through order 29, obtaining an analytic function below 3.01 on \(R\). Use that position in the exponentials. The coefficient norm of the true harmonic through 14 at weight \(R\) is below one by the stored projections with the \(2\cdot10^{-11}\) complex allowance of Section 709. For \(15\le j\le29\) each weighted coefficient is at most \(10^{72}\). In \(\bar c c\) a coefficient through 29 contains **at most one** index above 14. The same analytic factors, with or without the position exponential, cost less than \(2\exp(20\cdot1.51+\pi\cdot3.01)<10^{19}\). The two convolutions, the \(\pi\) factor and direct term therefore give
\[
 |[\epsilon^j]J_{\pm A}|<10^{98+13j}\qquad (j\le29).
\]
This last estimate would not follow by squaring the crude \(10^{71}\) bound.

For \(15\le j<220\) multiply the applicable amplitude bound by \(2\cdot20^j/(j-1)!\) to bound \(q_{j-11}\). For \(j\ge220\) use the all-orders bound directly. The [scalar checker](../computations/physicalcheck127.py) sums these majorants, doubling the term at 220 to include the rest. The successive ratio in that tail, even for the differentiated density, is below \(5\cdot10^{63}\delta<1/2\). The cost for \(q-P_3\) on \(\delta\) is below \(8.09\cdot10^{18}\). The cubic intervals in Section 709 then give the two-sided claim for \(q\). The normalized primitive is the positive average \(11\int_0^1 t^{10}q(tu)\,dt\), giving the same bounds.

For \(W\) multiply the bound on \(q_{j-11}\) by \((j-1)!/((j-12)!bF)\) and use power \(u^{j-12}\), with \(bF>10^{33}\). At \(h_2=10^{-110}\) the derivative remainder for \(q\) is below one. At \(1000h_2\) the remainder for \(W\) is below one and the derivative remainder times \(h_2\) is below \(10^{-15}\). At \(10^{-170}\) the derivative remainder itself is below one. Add the cubic and density coefficients of Theorem 240. The estimates remain local derivative estimates even though the sign of the primitive holds on the full original collar.

## 7. What this settles for onset

Retain the finite coefficient, extraction and remote premises of Sections 716–719 and 736. Write \(\rho=1+\delta\) and \(H_{m+1}\) for the real angular coefficient of the primitive on **this** circle. Then
\[
 C_m+d_m=C_m+\frac{(m+1)H_{m+1}}{b\rho^{m+1}}
       +\frac{m+1}{b}\int_0^\delta G(u)(1+u)^{-m-2}\,du.
\]
The last term is strictly positive on both parities. At the negative cut the reversed derivative and the change of parity cancel as in Section 736. The primitive normalization fixes its jump at the initial endpoints. Thus, for all remaining indices between 249 and the remote range, it suffices that
\[
 H_{m+1}\ge -b C_m\rho^{m+1}/(m+1).
\]
A cruder uniform sufficient lower bound is \(-b\delta\) since \(C_m>1\) and \(\rho^{m+1}\ge(m+1)\delta\). This is an extremely small permitted adverse angular magnitude. Neither the old absolute circle bound nor positivity of the jump yields this inequality. Indeed adding a negative monomial of degree 250 to a primitive in the comparison class leaves the entire germ and the preceding coefficients unchanged and can reverse the next coefficient. There is no proof here of continuation to 1.10, an angular bound for the physical function, or onset at 230.
