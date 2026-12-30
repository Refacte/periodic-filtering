# Finite-window drift of the offset-two boundary

This supplementary calculation uses the notation of Offsets.md. It is a mathematical extension of the cap classification. The derivative and asymptotic statements below are outside the current Lean checkpoint.

For \(k\ge2\) real put
\[
 A_k(\lambda)=\int_0^2 h(s)e^{\lambda s}
       \frac{F((2-s)/k)}{F(2/k)}\,ds.
\]
For each fixed \(\lambda\), \(A_k\) decreases strictly to \(L_2\) as \(k\) increases. To see this, set \(G(v)=F(v)/v^4=1+4u+10u^2+20u^3\) for \(0<v\le1\), \(u=1-v\), and extend \(G\) polynomially to \(v=0\). Then
\[
 E(v)=\frac{vF'(v)}{F(v)}
      =\frac{140u^3}{1+4u+10u^2+20u^3}.
\]
This decreases strictly in \(v\in(0,1]\), since its derivative in \(u\) is \(140u^2(3+8u+10u^2)/G(v)^2\). For \(0<s<2\), the log derivative of the ratio in the integrand with respect to \(k\), multiplied by \(k\), is \(E(2/k)-E((2-s)/k)<0\). The limit follows from the ratio of polynomial factors tending to one.

The zero-rate integral is elementary. With \(z=1/k\),
\[
 A_k(0)=
 \frac{\sum_{m=4}^7 c_m z^{m-4}
              (2^{m+2}-2)/((m+1)(m+2))}{16G(2z)},
 \qquad (c_4,c_5,c_6,c_7)=(35,-84,70,-20).
\]
In particular \(A_4(0)>3/16>A_5(0)\). For every \(k\ge5\) there is exactly one positive root \(r_k\) of \(A_k(r_k)=3/16\). It lies strictly below \(\lambda_2\) and increases strictly to \(\lambda_2\), since \(A_k\) is strictly increasing in \(\lambda\) and decreases pointwise to \(L_2\). Specifically, each fixed \(\lambda<\lambda_2\) eventually lies below \(r_k\). For \(0<\lambda\le\lambda_*\), the right test always passes, so the offset-two left test is exact. In particular this gives a finite transition even for \(k\ge8\) if the restriction \(\lambda\le1/4\) is relaxed.

For the asymptotic expansion set \(z=1/k\) and fix a bounded real neighborhood of \(\lambda_2\). Uniformly in \(0\le s\le2\) one has
\[
 \log G(v)=\log 35-\frac{12}{5}v-\frac{22}{25}v^2+O(v^3),
\quad
 \log\frac{G((2-s)z)}{G(2z)}
 =\frac{12}{5}s z+\frac{22}{25}(4s-s^2)z^2+O(z^3).
\]
Thus, writing \(L=L_2\) and \(\xi=\lambda+12z/5\),
\[
 A_k(\lambda)= L(\xi)+\frac{22}{25}z^2\big(4L'(\xi)-L''(\xi)\big)+O(z^3).
\]
The exact integral, after factoring \((1-s/2)^4 G((2-s)z)/G(2z)\), is real analytic around \((\lambda_2,0)\) by the finite polynomial numerator and the compactly supported exponential transform. Its \(\lambda\)-derivative is \(L'(\lambda_2)>0\) there. Taylor expansion of the implicit analytic solution gives
\[
 r_k=\lambda_2-\frac{12}{5k}
  -\frac{22}{25k^2}\left(4-\frac{L''(\lambda_2)}{L'(\lambda_2)}\right)+O(k^{-3}).
\]
The quotient in parentheses uses a weighted mean of \(s\) strictly between zero and two. In particular the second correction is strictly negative. The leading correction comes entirely from the linear term of \(\log G\).

## Completion for each fixed positive integer window length

To treat offset one, put
\[
 C_k(\lambda)=\int_0^1 s e^{\lambda s}\frac{F((1-s)/k)}{F(1/k)}\,ds.
\]
The same elasticity argument gives strict decrease in \(k\ge1\). The pairs \((C_k(0),C_k'(0))\) at \(k=1,2\) are respectively \((5/36,1/18)\) and \((1/18,7/384)\), by integrating the septic. For every \(k\ge2\) and \(0<\lambda\le\lambda_*\), convexity gives \(e^{\lambda s}\le1+(e^2-1)s\le1+7s\) on this interval. Thus \(C_k(\lambda)\le1/18+7(7/384)=211/1152<3/16\). For \(k=1\), the bounds \(e^{s/4}\le1+s/3\) and \(e^s\ge1+s\) show \(C_1(1/4)<3/16<C_1(1)\), yielding a unique crossing \(r_{\rm first}\in(1/4,1)\). The offset-two left test passes for \(k=1\), since on \(0\le s\le1\), \(F(2-s)=1\) and the integral over this part alone is at least \(1/2\).

Together with the upper rate threshold and the offset-three guarantee, these facts give the following least positive starting offsets.

| Window length | \(0<\lambda\le\lambda_*\) |
| --- | --- |
| \(k=1\) | 1 for \(\lambda\ge r_{\rm first}\), otherwise 2 |
| \(2\le k\le4\) | 2 |
| \(k\ge5\) | 2 for \(\lambda\ge r_k\), otherwise 3 |

For \(\lambda>\lambda_*\) no finite offset works for any window length. This table concerns eventual equality at every site from the given offset onward. It does not ask for equality at a single isolated site.

Run `python -B Notes/drift.py` from the article root for independent rational checks. The nonasymptotic classification at rates up to 1/4 is also proved by the Offset modules. The general fixed-window analysis above remains a written proof.
