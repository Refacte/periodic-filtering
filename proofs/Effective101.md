# A numerical left neighborhood of onset

Proof supplement for edition 101. This is an intentionally conservative certificate. Its main purpose is to turn the quantifiers in Theorem 87 into a closed test. No enumeration of physical coefficients up to the reciprocal of the displayed gap is needed.

## Statement and proof dependencies

Write \(\lambda_c=4\alpha_c\), with \(\alpha_c\) the nonzero positive root of \(\tanh(2\alpha_c)=\alpha_c\). If
\[
              0<\lambda_c-\lambda\le 10^{-100001},
\]
then for **every** integer \(n\ge1\) the four coefficients of \(t,a,J,-X\) are strictly positive. We use only \(0<\epsilon\le 10^{-100000}\), \(|\alpha-\alpha_c|\le 3\epsilon\) in the local rate branch of [the grid review](Grid-review101.md). Here \(\epsilon=1-\mu^2,\ z=-\mu,\ \alpha=\lambda/4\). We give a separate quantitative proof of the sign implication in Theorem 87, without assigning invented values to any qualitative big-O constants of that theorem.

* The [grid review](Grid-review101.md) supplies startup estimates and the correction to Theorem 85. The coefficient scaling is precisely §352, including \(t_1=1\).
* Use [Infinity100](Infinity100.md) for the continuum transforms and their frame, [Bridge100](Bridge100.md) and Theorem 86 for continuum lower bounds, [the axis review](Axis-review101.md) for perturbation on bounded rectangles, and [the moving fold review](Fold-review101.md) for the short cut. The proof uses the explicit perturbation estimates of the reviews.
* Set \(\eta=-\log(1-\epsilon),\ d=\eta/\epsilon,\ S_n=n\eta/2=d s_n,\ H=\pi/\eta\). We have \(1\le d\le1+2\epsilon\). In this coordinate the translated argument shifts by **exactly one**. The folded Fourier integral recovers \(\widehat f_n/d\). Both factors are important.

For economy take
\[
        \delta=10^{-100},\qquad B=10^{260},\qquad b=B/2,
        \qquad V=10^{10000},\qquad R=10^{-300}.
\]
\(B\) is an even integer. It is an analytic bound on the number of translations, not a loop length in the verifier. All coordinate norms of vectors and matrices below are maximum and induced maximum norms unless an integral or sum norm is specified.

## 1. Uniform estimates far to the right

Let \(u_n=\epsilon(\widehat a_n,\widehat t_n)\) at \(n\ge1\) and zero at degree zero. Write \(U=(a,t)\) for the continuum profiles in the direct sum of the two parities with the multiplication of §352. Put
\[
 F^\epsilon_\pm(y)=\sum_{n\ge1}(\pm1)^n u_n e^{-yS_n},
 \qquad F_\pm(y)=\int_0^\infty e^{-ys}(U_0(s)\pm U_1(s))\,ds.
\]
Each pair satisfies the current-plus-translated equations of Infinity100 with its own rate. The identity holds on the starting half-plane by exponential integrability as justified below. Scalar constants are removed from the equations and from the observable \(J\).

The following generous local estimates can be checked directly. With \(\mathcal C,\mathcal B\) as in Infinity100, on \(|a|,|t|\le 1\), \(|\alpha-\alpha_c|\le .01\), the two maps, \(J\), and their first derivatives are bounded by \(10^6\). This follows from the integral formula for \(S\), \(|1+a|\le2\), \(.94<|\alpha|<1\), \(|\chi|<2\), \(|r|<.04\) and the exponential formulas. At input radius .7 and parameter distance at most .001 the Jacobians are Lipschitz with constant \(10^9\), including parameter variation, by Cauchy. Near zero, on a ball of radius \(r_0\le10^{-3}\), the sum of the norms of the nonlinear remainders costs at most \(10^9 r_0^2\), and their Lipschitz cost is at most \(10^9 r_0\). Indeed the majorant per map and coordinate comes from \(10^6\sum_{k\ge2}(k+1)r_0^k\). These estimates hold in the convolution sum norm as well. For a bound uniform in the rate take the real rates in the stated interval, using the complex disk only for derivative estimates.

For \(S_n\ge\delta\), the linear coefficient matrix at \(x=(-1)^n e^{-S_n}\) has inverse norm at most \(10^{108}\). At the critical rate \(|\det M(x)|> 2(1-|x|)(1-r)\ge .9\delta\) by §353. The adjugate is bounded by \(10^6\) by the matrix formula there. The perturbation is at most \(10^{10}\epsilon\), so the inverse estimate follows by a geometric series. The continuum bound is the same for \(s\ge\delta\).

For the continuum use the sum of the two parity integrals of the coordinatewise maximum. For the grid sum the coordinatewise maximum over all positive indices. Weight by \(e^{-bs}\) or \(e^{-bS_n}\). Then
\[
 \|U\|_{1,b},\ \|u\|_{1,b}\le 10^{-123},\qquad
 \sqrt s e^{-bs}|U_i(s)|\le100,\qquad
 \sqrt{S_n} e^{-bS_n}|u_n|\le100\eta.                       \tag{1}
\]
In fact the initial interval through \(\delta\) contributes at most \(100/\sqrt b\) to each sum by the startup bound \(10/\sqrt{s}\), using decreasing right sums of mesh \(\eta/2\) on the grid. For the tail apply the nonlinear map with inverse matrix just bounded. On the ball of radius \(10^{-123}\) the Lipschitz factor is below \(10^{-5}\) and the prescribed initial segment plus the image of the tail stays in the ball. For the supremum distribute the square root of the output argument using \(\sqrt{\sum x_j}\le\sum\sqrt{x_j}\). One factor takes the supremum, all others their sum norms. The same differentiated majorant times \(10^{108}\) is below \(10^{-5}\). Iterate with zero tail, pass to the limit, and identify by triangularity on the grid and the one-new-slot argument of Infinity100 in the continuum. For the latter use short strips starting at \(\delta\) instead of two. Almost everywhere bounds pass by continuity. This proves (1), independently of any large-order signs.

### Two useful consequences

For \(B\le x\le B+30\) and either character we have
\[
 \int |F^\epsilon_\pm(x+iv)|^4\,dv,\quad
 \int |F_\pm(x+iv)|^4\,dv <10^{12}.                            \tag{2}
\]
Integrate over one full period on the grid and the real line for the continuum. Apply Parseval to the square of each coordinate. The continuum convolution square has supremum at most \(4\cdot100^2\pi\) by the beta integral. On the grid the bound is \(10^6\eta\) since
\(\sum_{j=1}^{n-1}1/\sqrt{j(n-j)}\le 4\) by splitting at the middle and integrating the decreasing inverse square root. Both squares have sum norm at most one. The factors from Parseval are \(2\pi\) and \(4\pi/\eta\), respectively. Summing the two coordinate bounds suffices.

A product of between one and four coordinates on a seed line \(x\ge B\) has inverse density bounded at \(S>0\) by
\[
               10^4 e^{-(B-b)S}/\sqrt S.                        \tag{3}
\]
For grid coefficients include a factor \(\eta\) on the right. This follows by distributing the square root as in (1) and summing the parity choices, or directly in the parity sum norm. We mean the inverse as a function of frequency \(v\), so the exponential damping remains in (3).

## 2. Comparison on the seed lines

Uniformly on \(B\le x\le B+30\), we claim
\[
 \begin{split}
 |F^\epsilon_\pm(x+iv)-F_\pm(x+iv)|&<10^{-48000} && (|v|\le 2V),\\
 |F^\epsilon_\pm(x+iv)|,\ |F_\pm(x+iv)|&<10^{-4900}
       &&(V/2\le|v|\le H+1).                                    \tag{4}
 \end{split}
\]
The continuum high bound also holds beyond \(H+1\). In either estimate discard the part \(s,S_n>\delta\) for a cost below \(10^{-100000}\) by (1).

Here are details of the quadrature error. On the remaining grid replace each \(u_n\) by \(\eta U_{n\bmod2}(S_n)\). Its total absolute error without damping is below \(10^{400}\sqrt\eta\). For the normalized entries use the startup discrepancy \(\le10^{300}\epsilon^{2/3}\), bounded analytic profiles through radius \(10^{-96}\), the elementary difference \(S_n-s_n\le2\epsilon s_n\), and \(1\le d\le1+2\epsilon\). The unnormalized profiles and their derivatives satisfy
\[
 |U_i(s)|\le10s^{-1/2},\qquad |U'_i(s)|\le 10^{102}s^{-3/2}
       \quad (0<s\le\delta).
\]
Differentiate the weights \(l^{2q_i}s^{q_i-1+\rho s}/\Gamma(q_i)\) and use Cauchy on the normalized entries. The odd mesh weight divided by the continuum weight at \(s_n\) differs from one by at most \(10\epsilon/s_n\). Indeed for \(m\ge1\) the Wallis bounds \(1/\sqrt{\pi(m+1/2)}\le C_m\le1/\sqrt{\pi m}\) suffice, and the first index has ratio \(\sqrt{\pi/2}\). Even weights agree. Thus one sums at worst a constant \(10^{305}\) times
\(\eta(\epsilon^{2/3} S_n^{-1/2}+\epsilon S_n^{-3/2})\).
This proves the absolute replacement estimate.

On each parity the sample spacing is \(\eta\). The offset is \(\eta/2\) or \(\eta\). For the damped function on \([\eta,\delta]\) its total variation, including the end jumps, is at most \(10^{270}/\sqrt\eta\) by the displayed derivative bound and \(x\le B+30\). Integrating the first cell separately, comparing each sample with the integral over its cell and varying the phase there gives error below
\(10^{280}(\sqrt\eta+|v|\eta)\). This proves the first assertion of (4).

For the high band split at \(q=1/|v|\). The initial contribution through \(q+\eta\) is at most \(200\sqrt{q+\eta}\). For the rest use summation by parts, bounding partial geometric sums by \(10/(|v|\eta)\) because \(0<|v|\eta\le\pi+\eta\). On \([q,\delta]\) the same variation estimate can be sharpened to \(10^{104}/\sqrt q\) uniformly in \(x\) since the damping is monotone between zero and one. Thus the total is at most \(10^{107}/\sqrt{|v|}\) plus the absolute replacement and discarded tails. To keep the stated \(10^{-4900}\) bound use the sharper observation that \(s|(\log s^{\rho s})'|<1\) and \(s|V_i'(s)|<1\) on this interval for each normalized entry \(V_i\), by its disk bound. Hence \(|U_i'(s)|\le100s^{-3/2}\), so \(10^{107}\) can be replaced by \(10^6\). The ordinary integration by parts estimate is identical for the continuum. This proves (4).

## 3. A polynomial loss across many translations

For \(1\le\Re y\le B+1\) and \(|\Im y|\le 2V\), first stay in the region \(\Re y\ge20\) or \(|\Im y|\ge25\). There we have an explicit common frame. In the notation of Infinity100, \(W_y=\Re y+.8|\Im y|+20\), \(W_{y+1}=W_y+1\), and \(|u(y)|\ge25,\ W_y\le2.1|u(y)|\). This scalar \(u(y)\) is unrelated to the sequence \(u_n\). Let
\[
 E_y=|P(\xi(y))^{-1}(F^\epsilon_\pm(y)-F_\pm(y))|,
\]
taking the larger over both signs, with their own \(\xi\). We use the following implication while continuing to the left,
\[
 E_{y+1}\le10^{-39000}
 \quad\Longrightarrow\quad
 E_y\le(1+12/W_y)E_{y+1}+10^{14}\epsilon .                    \tag{5}
\]
To verify it, subtract the equations at the continuum and perturbed rate. Precondition at the **polynomial** approximation as in Infinity100, using the same frames on both sides of the shift. The derivative on the next error has norm at most \(1+5/|u|\le1+10.5/W_y\). The residual change at the exact continuum inputs due to the rate is below \(10^{12}\epsilon\) after preconditioning by \(Q^{-1}\), whose norm is below 2.5. In both current and next coordinates combined the remaining Lipschitz cost is at most
\[
 10^{11}\big(10^{-17}(36/W_y)^{20}+10^{-38000}+3\epsilon\big)
       <.01/W_y .
\]
Indeed the continuum error in physical coordinates is at most \(3\cdot10^{-17}(36/W_y)^{20}\), the frames have norm below three, and all coordinates are inside .7. The displayed factor follows from the two block derivative bounds in §1, including both frame factors and the inverse. For the last inequality \(36\le W_y\le 10^{10001}\) is enough. Solving the resulting contraction in the current correction gives (5), since division by \(1-.01/W_y\) is covered by the specified slack. The iteration stays in the trial ball \(10^{-38000}\). Analytic dependence and pointwise uniqueness in that ball glue the solutions in successive strips, including the match to the original half-plane where (4) holds. For this match start on \([B,B+1]\), with an open overlap available by (4) and the slack of the estimates.

The seed has \(E_y<10^{-47990}\) since \(P^{-1}=Q^{-1}\mathcal C'(f(\xi))\). The product through any \(j\le B+1\) translations is at most
\[
 \prod_{i<j}(1+12/(W_y+i))\le (1+j/W_y)^{12}<10^{3140}
\]
by Bernoulli's inequality and telescoping. Including all forcing terms shows \(E_y<10^{-44000}\) throughout, validating the induction hypothesis. Thus the physical and observable discrepancies are below \(10^{-43000}\). For \(J\) use the same analytic bound including its subtracted constant.

This calculation is why translating \(B\) times is affordable in the proof. A fixed amplification larger than one at every step would not be covered by the chosen gap.

In the remaining region between real parts \(3/2\) and 20, with \(|\Im y|\le26\), invoke [the axis perturbation bounds](Axis-review101.md). The hypotheses on \(\Re y\ge20\) for the seeds used there follow from (4) and (5). On the regular tiles one obtains errors below \(10^{-100}\) in the vector, hence below \(10^{-90}\) for \(J\) including the constant adjustment. For bounded arguments here the formulas of §353 on \(|a|,|t|\le1.36\) give derivative bounds below \(10^7\). On the translated collar the same vector bound applies on the whole smaller disk. The perturbed and unperturbed regular branches are matched separately by uniqueness, and the continuations agree on the connected overlap with the frame region.

The hypotheses of [the moving fold lemma](Fold-review101.md) are now satisfied. In particular there is a single moving plus fold \(\widetilde\omega_\epsilon\) in the collar with
\[
 |\widetilde\omega_\epsilon-\omega|<10^{-82}.
\]
The lower real branch is the physical continuation. The plus branch extends down to the two lips at \(c=3/2\), the minus branch is regular there, and for either scalar observable
\[
 B_\epsilon(x)=-\Im F^\epsilon_{+,f}(x+i0)\ge0
 \quad(c\le x\le\widetilde\omega_\epsilon),
 \qquad B_\epsilon(x)>.004\quad(29/16\le x\le233/128).           \tag{6}
\]
Here and below \(F_{\pm,f}\) denotes the scalar observable applied to the appropriate solution. In the variable of Theorem 87 the exponent is \(d\widetilde\omega_\epsilon\), so the bound on the rescaled exponent must be multiplied by \(d\) and the dilation of the reference exponent included as well.

## 4. The very high frequencies

The remaining heights can be arbitrarily large relative to \(V\). We give a uniform analytic bound for the composition of \(B\) implicit steps, also needed to control the length of the Fourier integral.

Let \(\Phi_\alpha(v)\) solve \(\mathcal C_\alpha(w)+\mathcal B_\alpha(v)=0\) for the current variable \(w\) near zero. Subtract both constants as above. Use fixed coordinates \(P_0\) of Infinity100. At \(\alpha_c\) the linearization is \(-\operatorname{diag}(1,r_c)\) in these coordinates. Both \(P_0\) and \(P_0^{-1}\) have norms below ten from their formulas, and the critical current inverse has norm below \(10^2\) by §353. With \(|q|\le10^{-40}\), \(|\alpha-\alpha_c|\le10^{-40}\), one has
\[
 |P_0^{-1}\Phi_\alpha(P_0q)|
 \le |q|+10^{20}(|\alpha-\alpha_c|+|q|)|q| .                   \tag{7}
\]
Indeed subtract the critical linear part and precondition the current correction by \(P_0^{-1}C_0^{-1}\), of norm below \(10^3\). In the ball of radius \(2|q|\) the extra derivative cost in each coordinate block is at most \(10^{15}\cdot(30|q|+|\alpha-\alpha_c|)\) by §1. Integrate from zero for the displacement, then use the same bound for the current contraction. These are complex polydisks. This also proves holomorphy, including at \(q=0\).

Take \(|v|\le R,\ |\alpha-\alpha_c|\le R\). Starting with \(|q|\le10 R\), each intermediate vector in the fixed coordinates remains below \(20R\) since
\[
       B\,10^{20}(21R)(20R)<R.
\]
Every composition through \(B\) steps exists, and the scalar result \(G_\alpha(v)\) after \(B\) steps, for either \(t\) or \(J-J_0\), is analytic in the joint polydisk, vanishes at \(v=0\), and has modulus below one. This uses no assumption of a globally unique inverse.

For \(V/2\le|\Im y|\le H+1\) start on \(B\le\Re y\le B+30\), where (4) gives physical inputs of modulus below \(10^{-4900}\). Repeated application of (7) continues both characters to real part one. The continuing small solutions agree on every overlap by local uniqueness. They agree with the solutions of §3 by the identity theorem on each connected overlap leading back to the right. They also agree across the band endpoints after exchanging characters, by the same uniqueness and the starting translation identity. This proves the continuation needed for a finite rectangle. In particular on either line \(x=21,3/2\), for \(|v|\ge V\) in the physical band,
\[
 F^\epsilon_{\pm,f}(x+iv)=G_\alpha\big(F^\epsilon_\pm(B+x+iv)\big).  \tag{8}
\]
Here \(B\) is even. The same identity holds at the critical rate for the continuum up to arbitrarily large \(|v|\), by (4), (7) and agreement with the frame construction. In the continuum one can also see this from the uniform decay of the frame at those heights.

## 5. A frequency integral bound without a factor equal to the period

Write \(P_\alpha\) for the Taylor polynomial of \(G_\alpha\) in the two seed coordinates of total degrees one through four. For each degree \(j\) there are \(j+1\) coefficients, each bounded by \(R^{-j}\), and the coefficient change from \(\alpha_c\) by \(6\epsilon R^{-j-1}\), by Cauchy. The remainder on \(|v|\le10^{-4900}\) in the **seed variable** has modulus at most \(10 R^{-5}|v|^5\). Consequently on the high bands the integral of the remainder on each line for each character, in either model, is bounded by
\[
              10 R^{-5}\,10^{-4900}\,10^{12}<10^{-3380}           \tag{9}
\]
by (2). No derivatives of the discrete solution on the expanding band enter the estimate.

For clarity let \(S=S_n\), \(p=(-1)^n\), and let \(\mathcal I^\epsilon_x(S)\) denote the integral of
\[
     e^{ivS}\{F^\epsilon_{+,f}(x+iv)+pF^\epsilon_{-,f}(x+iv)\}
\]
over \([-H,H]\), with the appropriate lips at \(v=0\). Define \(\mathcal I_x(S)\) analogously over the whole real line in the continuum. In that expression \(p\) selects the parity and \(S\) is the same real number in both integrals. We claim for \(S\ge\delta\),
\[
 \begin{aligned}
 |\mathcal I^\epsilon_{21}(S)-\mathcal I_{21}(S)|&<10^{-3000},\\
 |\mathcal I^\epsilon_{3/2}(S)-\mathcal I_{3/2}(S)|&<10^{-80}.    \tag{10}
 \end{aligned}
\]

Subtract the polynomial on **the entire integration range** on each side, even where (8) is not used. Its integrated contribution separately is below \(10^{-10000}\). Indeed on the grid the two characters fold back into a full period, by translation of the polynomial of the seed. Multiply the corresponding coefficient by \(4\pi/\eta\). In the continuum use the ordinary inverse on each character. Both bounds follow from (3), including at most fourteen monomials and \(R^{-4}\) per coefficient, since \((B-b)\delta=5\cdot10^{159}\). The continuum inverses at \(S>0\) are justified for these products by the decay of the seed transforms and their first derivatives and integrability of their second derivatives. This follows from Infinity100 and the product rule, or by Fourier inversion of the density multiplied by \(s^2\) followed by two integrations by parts. All the convolution densities are continuous on the positive axis by the local integrable power bounds. Dropping the large frequencies of the linear part without this full-range subtraction would not be justified by its absolute integral.

On \(|v|\le V\) the difference of the two subtracted polynomials evaluated at their respective seeds is below \(10^{-46000}\) by (4), the coefficient comparison and the seed bounds (1). On the same band, discrepancies of the actual scalar transforms are below \(10^{-43000}\) except for the segment \(|v|\le26\) on \(x=3/2\), where \(10^{-90}\) suffices by §3. Integrate these discrepancies directly, paying \(2V\) only on the smaller-error region. The remaining integrals use (9). This proves (10).


## 6. An explicit all-order conclusion

When \(S_n<\delta\), apply the startup signs, as \(s_n\le S_n\). For \(\delta\le S=S_n\le200\) use the regular line at 21. On the starting right line Fourier extraction gives the grid coefficient multiplied by \(4\pi/\eta\) after folding. The horizontal sides cancel because translation by \(2iH\) exchanges characters and \(e^{2iHS}=p\). On the continuum side ordinates tend to infinity with vanishing horizontal cost by Infinity100. Hence
\[
 \left|\widehat f_n/d-f_{n\bmod2}(S)\right|
    \le \frac{e^{21S}}{4\pi}10^{-3000}<10^{-1100}.                \tag{11}
\]
For \(S\le3\) the lower bound in Bridge100 is at least \(.014\exp(-2/e)/(2\cdot5040)>10^{-7}\) in unnormalized units, since \(S^{q_i-1}\ge1/2\) and \(S\log S\ge-1/e\). For \(S\ge3\) use §368, where \(\exp(1.5S)/S^2\) is increasing. This proves both signs in the middle range.

Finally take \(S\ge200\) and move both characters to \(c=3/2\), keeping the oriented plus cut. No comparison of exponentials with different fold positions is required. The same cancellation gives
\[
 \frac{2\pi}{d}\widehat f_n
   =\int_c^{\widetilde\omega_\epsilon} e^{xS} B_\epsilon(x)\,dx
        +\tfrac12 e^{cS}\mathcal I^\epsilon_c(S).
\]
The continuum vertical integral has modulus below \(10^{10}\). Indeed up to height 26 the scalar moduli are below \(10^6\) by the tile bound and the elementary formulas, also on the lower half by conjugation. On each remaining ray integrate by parts twice. At height 26 the modulus and first derivative are below \(10^6\) by the radius .5 disk in Infinity100 and Cauchy, and the integral of the absolute second derivative is below one. Thus the absolute cost after division by \(e^{cS}\) of the grid vertical term is below \(10^{10}\) by (10). On the other hand the positive cut in these units contributes more than
\[
       \frac{.004}{128}\exp(5S/16)>10^{20}
\]
by (6). This proves strict signs for both \(t,J\) at every index, and the hat and chord in §308 recover \(a,-X\). The endpoint of the asserted interval is included on the left. The argument makes no assertion at the critical rate itself.

### What the endpoint gives

It is now possible to prescribe one specific compact rational input to Theorem 81 that includes the entire unresolved rate range. Refine the known bracket of \(\lambda_c\) with certified comparisons to enclose it in \([L,U]\) of width at most \(10^{-100002}\), and use
\[
 [\,291/250,\ L-10^{-100002}\,].
\]
The right endpoint is strictly subcritical and lies inside the proved onset interval. An executable algorithm for producing and verifying this rational input is supplied with this edition. This reduction does not run the compact decision algorithm itself. The astronomical scale of the endpoint precludes treating the reciprocal as a practical range of indices to enumerate.

The [endpoint verifier](../computations/endpoint101.py) uses Newton only to propose an integer. It verifies opposite signs independently by ball arithmetic at 350,000 bits. Concavity and the known nonzero critical root identify the bracket. The [saved numerator](../computations/endpoint101.txt) defines the upper rate of the compact test, with denominator \(10^{100003}\). Its distance from onset is strictly between \(10\) and \(14\) times \(10^{-100003}\). Default replay verifies the exact saved bytes.
