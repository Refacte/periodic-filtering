# A second derivative test with two active constraints

This is a separate conditional test. It uses two exact endpoint corrections beyond the leading term. Even when these are available, a bound on the analytic remainder is still needed. The [rational checker](../computations/second115.py) and [transcript](../computations/second115.log) verify the numerical inequalities given the input bounds below. Run `python -B second115.py` from the [computations directory](../computations/README.md). The checker also reruns [norm115.py](../computations/norm115.py).

## Inputs and normalization

Use the notation of [the norm review](NormReview115.md), in particular \(m=n-2\), \(b=L-K\), \(w_n=A^{n-1}/m!\), \(x_n=(-1)^nB_n\). Assume that the physical coefficients have the expansion
\[
 \frac{w_n x_n}{b}=\frac{L+(-1)^n K}{b}
       +\frac{a_{n,1}}m+\frac{a_{n,2}}{m(m-1)}+O(m^{-3}),
 \qquad
 577\le a_{n,1}\le578,\quad 206000\le a_{n,2}\le206100.
\]
The \(a_{n,j}\) depend only on parity. The form of the expansion follows from Section 540 with three terms. The two numerical intervals need separate verification from the physical logarithmic jets. They must refer to the normalized coefficients in this display. Only enclosures of the two jets are needed to verify the **margins**, while the **subtraction** below is defined using their exact values. A fixed nonzero error even at the second correction leaves a nonsummable derivative tail.

Let \(J\in\{11,34\}\). For \(3\le j<J\) take the fixed \(c_{n,j}\) from the norm review, irrespective of their accuracy as higher endpoint coefficients. Define
\[
 U_n=\frac{L+(-1)^nK}{b}+\frac{a_{n,1}}m+\frac{a_{n,2}}{m(m-1)}
         +\sum_{j=3}^{J-1}\frac{c_{n,j}}{(m)_{\underline j}},
 \quad g_n=\frac{w_n R^{-n}n^{-3/2}}{b},\qquad v_n(C)=U_n-C g_n.
\]
Here \(R=.202895118378028313\) and the amplitude \(C\) ranges over \(I=[.0485,.056]\). Define \(D_C\) as in Section 558 but with \(\widehat M_n=bv_n(C)/w_n\) for \(n\ge35\). Its coefficients from degree 33 onward are \(w_n x_n-b v_n(C)=O(m^{-3})\), so \(D_C''\in H^2\). Put
\[
 s_n=\frac{m(m-1)}{227\cdot226},\qquad r=s_{230}=\frac{228}{226}.
\]

## Result

For every \(C\in I\), put
\[
 M(C)=\min\{C g_{229}-U_{229},\ r(U_{230}-C g_{230})\}.
\]
Both entries are positive. Then
\[
 \frac{\operatorname{dist}_{H^2}(D_C'',\mathcal P_{224})}{b\cdot227\cdot226}
           <M(C)
 \quad\Longrightarrow\quad N_{\rm alt}=230.
\]
The exact threshold for this symmetric coefficient comparison is \(M(C)\). Its largest value as a function of the center amplitude occurs at
\[
 C_*=\frac{U_{229}+r U_{230}}{g_{229}+r g_{230}},\qquad
 M(C_*)=\frac{r(g_{229}U_{230}-g_{230}U_{229})}{g_{229}+r g_{230}}.
\]

| Terms \(J\) | \(M(.0485)\) exceeds | Interval for \(C_*\) | Fixed \(C\) | \(M(C)\) exceeds | \(M(C_*)\) below |
|---:|---:|---:|---:|---:|---:|
|11|10.22|(.052154,.052165)|.052158|13.60|13.62|
|34|8.05|(.055358,.055368)|.055361|14.40|14.42|

These choices maximize or nearly maximize the radius of a ball around a **moving center**. The physical distance to its center also changes. The last section treats that dependence.

## Proof

The [checker](../computations/second115.py) uses monotonicity in the stated input intervals. In particular it verifies the signs at 229 and 230 throughout \(I\), the intersection and the two radius bounds, and \(s_n v_n(C)>15.3\) for \(231\le n\le239\) at the largest \(C\). For \(n\ge240\) one has \(m Cg_n<1\). The inequality holds at 240 with \(C=.056\), and \(g_{n+1}/g_n<.43\). Since \(c_{n,3}>56\cdot10^6\), \(c_{n,4}>13\cdot10^9\), and all remaining fitted coefficients are positive,
\[
 \begin{split}
 m(m-1)v_n(C)&>m(m-1)+576(m-1)+206000\\
    &\hspace{8mm}+\frac{56\cdot10^6}{m-2}
                  +\frac{13\cdot10^9}{(m-2)(m-3)}\\
 &>206000+2\sqrt{576\cdot56\cdot10^6}+2\sqrt{13\cdot10^9}\\
 &>790000>15.3\cdot227\cdot226 .
 \end{split}
\]
Pair the first summand with the last, and the second with the penultimate, in the arithmetic-geometric mean inequality. Therefore every later mode has larger scaled margin than the two-mode minimum, since \(M(C)\le M(C_*)<14.42\). The minimum of the two affine margins increases to their intersection in \(I\) and then decreases.

Two derivatives shift \(z^{227}\) to \(z^{225}\). Hence the normalized distance is the square root of
\[
 \sum_{n\ge229}s_n^2\left|\frac{w_n x_n}{b}-v_n(C)\right|^2 .
\]
Strict inequality preserves all the indicated signs. For any larger radius a perturbation in a minimizing coordinate alone can reverse that sign. This sharpness concerns the comparison based only on an arbitrary residual with the stated norm. No such perturbation is asserted to satisfy the physical recurrence.

## Optimizing the actual criterion

Write \(Y_n=s_n(w_n x_n/b-U_n)\), \(Z_n=s_n g_n\) for \(n\ge229\). In this paragraph \(Y,Z\) denote vectors in the real sequence space \(\ell^2\). The squared left side is \(\|Y+C Z\|^2\). The direction is explicit, with \(1023.78<\|Z\|<1023.79\). The checker sums through 242 and bounds the squared tail by \(4Z_{243}^2/3\) since \(Z_{n+1}/Z_n<A/(R(n-3))<1/2\).

For either interval cut out of \(I\) by \(C_*\), write the active affine margin as \(\alpha C+\beta\). A successful amplitude on that interval exists exactly when the minimum of
\[
 \|Y\|^2-\beta^2+
      2C(\langle Y,Z\rangle-\alpha\beta)
        +C^2(\|Z\|^2-\alpha^2)
\]
is negative. Its quadratic coefficient is positive because \(|\alpha|\) is one coordinate of \(Z\) and the others do not vanish. Thus only the projection of
\[
 \frac{\alpha\beta-\langle Y,Z\rangle}{\|Z\|^2-\alpha^2}
\]
onto the closed interval need be tested. This reduces the search over the entire continuum to at most two candidates. In a rigorous calculation one can use any certified trial amplitude giving a strict inequality. The scalar quantities \(\|Y\|^2\) and \(\langle Y,Z\rangle\) require independent physical estimates. The optimization itself supplies neither.
