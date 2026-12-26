# The determinant on the initial discrete interval

Using [Sections 322–324](../paper/Onset98.tex), one can avoid discretization error completely at very small scaled times. This proof has only a few new scalar checks. They are rational inequalities in [startup102.py](../computations/startup102.py) with [output](../computations/startup102.log). The earlier [critical98.py](../computations/critical98.py) checks the input boxes for the center and width.

## Result and normalization

Write \(h=-\log(1-\epsilon)\), \(S_n=nh/2\), distinguishing this mesh parameter from the width \(1+a\) in Section 331. Work on the true subcritical branch with \(3.829\le\lambda<\lambda_c\) and \(0<\epsilon\le .001\). In the notation of Section 322 set
\[
 \widehat J(w)=J(\sqrt\epsilon\,w),\qquad
 t(\sqrt\epsilon w)=\sqrt\epsilon P+\epsilon K,\qquad
 a(\sqrt\epsilon w)=\sqrt\epsilon A+\epsilon B.
\]
For \(m\epsilon\le .001\),
\[
 [w^{2m+1}]\widehat J>.83\sqrt\epsilon\,P_{2m+1}>0,\qquad
 [w^{2m}]\widehat J>1.35\epsilon [P^2]_{2m}>0\quad(m\ge1\text{ for the even bound}).
\]
Both center signs are strict by Section 322. These inequalities include every positive degree with \(S_n\le .001\), since \(m\epsilon\le mh\le S_n\). In particular they apply when \(0<h\le10^{-20}\) and \(|\alpha-\alpha_c|\le2h\) on the specified branch, since \(3.830016<\lambda_c<3.830017\), \(\lambda=4\alpha\), \(\epsilon<h\). They hold for every positive \(t_1\). Changing the argument by a positive factor multiplies each degree-\(n\) quantity on both sides by the same factor to the \(n\)th power. Removing the argument change \(\sqrt\epsilon\) also preserves signs.

## The signed kernel

Let \(S(b)=\sinh(b)/b,\ \chi=\tanh\alpha\). In
\[
 J=((1+a)^2+(\chi-t)^2-4)S(\alpha(1+a))+2(\chi-t)(1+a)S'(\alpha(1+a))
\]
write \(d_{j\ell}=[a^j t^\ell]J\) for this subsection only. Define \(s_j=\alpha^j S^{(j)}(\alpha)/j!\) and \(v_j=\alpha^j S^{(j+1)}(\alpha)/j!\), with negative indices set to zero. Then
\[
\begin{aligned}
 d_{j0}&=(\chi^2-3)s_j+2s_{j-1}+s_{j-2}+2\chi(v_j+v_{j-1}),\\
 d_{j1}&=-2\chi s_j-2(v_j+v_{j-1}),\\
 d_{j2}&=s_j .
\end{aligned}
\]
For \(.957\le\alpha\le .958\), use \(.74<\chi<.75\), \(1.15<S<1.17,\ .34<S'<.36,\ .42<S''<.44\) at \(\alpha\). These follow by summing through degree 19 of the positive series, using the exponential tail \(x^{20}/(20!(1-x/21))\) for \(0<x\le2.4\). For \(S^{(j)}\) use \(x^k/(k!(k+j+1))\) for \(k\equiv j\bmod 2\). The hyperbolic tangent comparisons reduce to bounds on \(e^{2\alpha}\). Dropping the positive \(v_2\) term still gives
\[
 d_{10}>2.552,\qquad d_{20}>1.900,\qquad d_{01}\ge-2.475,\qquad d_{11}>-2.081.
\]
For \(j\ge3\), \(S^{(j)}(\alpha)\le S^{(j-2)}(\alpha)\) termwise, so \(s_{j-2}\ge j(j-1)s_j/\alpha^2>3s_j\). Thus the only terms that can lower a positive-degree coefficient have \(\ell=1\).

## Leading weights

Take a factor of \(A\) or \(P\) to have weight one and a factor of \(B\) or \(K\) to have weight two. By Section 322, coefficientwise in the degrees needed,
\[
 1.34P\preceq A\preceq1.35P,\qquad 0\preceq B\preceq.0006P^2,\qquad
 .06P^2\preceq K\preceq.12P^2.
\]
For odd degree the weight-one part in units of \(\sqrt\epsilon P_n\) is at least \(2.552(1.34)-2.475>.944\). For even positive degree the weight-two part, after division by \(\epsilon\), is
\[
 d_{10}B+d_{01}K+d_{20}A^2+d_{11}AP+d_{02}P^2 .
\]
The \(B\) term is positive or zero. In units of \([P^2]_n\) the lower bound is
\[
 -2.475(.12)+1.900(1.34)^2-2.081(1.35)+1.15>1.455 .
\]
The negative \(K\) term must be charged even though the leading width term can be discarded.

## Simultaneous bound on every remaining weight

Let \(p=1\) or \(2\) according to the parity above. A term of weight \(q>p\) can contribute only when \(q-p\) is even. After replacing \(A,B,K\) by their upper bounds, each monomial contributes a scalar times \(\epsilon^{q/2}[P^q]_n\). Repeated use of \([P^3]_{2i+1}\le 8iP_{2i+1}\) from Section 322 gives
\[
 \epsilon^{(q-p)/2}[P^q]_n
 \le(8m\epsilon)^{(q-p)/2}[P^p]_n\le .008 [P^p]_n .
\]
The last reduction for an odd output can use the current degree because the bound on \(P_n\) was already proved independently of \(J\). For \(n=1\) there are no higher weights.

The sum of all unweighted absolute multipliers of the negative terms, including those already used, is at most
\[
 (1+.12)\sum_{j\ge0}(-d_{j1})(1.35+.0006)^j
 = 2(1.12)\{\chi S(\alpha u)+uS'(\alpha u)\},\qquad u=2.3506 .
\]
This includes every binomial choice of odd and even widths. By monotonicity, \(\alpha,\chi<1\) and \(S(u)+uS'(u)=\cosh u\), this is at most \(2(1.12)\cosh(2.4)<13\). The loss beyond the leading weights is therefore less than \(.104\) in each set of units. The stated strict bounds follow.

This proof uses no limiting quadrature or a priori positive sign of the discrete determinant. It places no constraint on the size of \(n\) beyond the product \(m\epsilon\).
