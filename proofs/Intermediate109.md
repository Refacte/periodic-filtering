# Closing the intermediate interval by truncating the Borel transform

Use the hypotheses of [Theorems 119](AllWeights108.md) and [120](../paper/Cone108.tex). In particular the regular forward steps have uniform analytic coefficient bounds about the critical inputs. Let \(\tau=1/(2\pi)\), \(a=-\log r\), \(A_f=a/\tau\), \(R=R_0=\mathfrak b(S_0)\) and \(H_*=\mathfrak b(\mathcal H)\). Use \(x=1+k\), \(J(q)=\mathrm e\tau q\) and \(l_Y(q)\) as in Section 487. Reciprocals of infinity are zero.

## Result

When \(A_f<R<\infty\), the equality
\[
                        l_S(q)=J(q)
\]
holds throughout the missing interval \(q_c<q<2\pi/R\) of Theorem 120, including for each fixed nonzero real row \(L\). Consequently for \(R<\infty\) the full local law is
\[
  l_{LS}(q)=l_S(q)=
  \begin{cases}
       e^{a q}/R,&0\le q\le q_c,\\
       J(q),&q\ge q_c.
  \end{cases}                                                    \tag{1}
\]
Here \(q_c\) is the first positive solution of \(J(q)=e^{a q}/R\). For \(R=\infty\) use \(J\) throughout, as in Theorem 120. For every \(q\ge0\) this gives
\[
                 l_{LV}(q)=l_V(q)=\max\{l_S(q),1/H_*\}.           \tag{2}
\]
For positive \(q\) the ratio of an individual normalized entry to the envelope in (1) is understood at the level of local limsup root rates. We do not claim pointwise asymptotics of each coefficient.

The issue with using the original derivative Borel transform is the possible obstruction at \(R\). We instead truncate at degree \(m\) proportional to a target distance \(X\). A weight depending on both \(x\) and \(X\) handles the full finite interval of sites. All the following arguments through Part 5 concern \(A_f<R<\infty\).

## 1. Choice of scales

Put \(s_c=1/(\tau q_c)\). Then \(s_c>R\) and
\[
           y-a-y\log(y/(\tau R))>0
             \quad(\tau R\le y<\tau s_c).
\]
Indeed the left side is positive at \(\tau R\), decreases thereafter and vanishes at \(1/q_c\) by the equation for the first crossing. Fix any
\[
            A_f<r_0<r_1<R<T<s_c .
\]
Choose \(\mu\) slightly greater than \(\tau T\), then \(s_1\) strictly between \(T\) and \(\mu/\tau\), so that \(\mu<1/q_c\). We can take \(a'>a\) close to \(a\), \(0<\beta<1\) close to one, and \(\alpha_-<\tau<\alpha_+\) arbitrarily close to \(\tau\), satisfying
\[
 \alpha_- r_0>a',\qquad
 \mu\log^+(s/R)<\beta(\alpha_-s-a')
                            \quad(r_0\le s\le s_1).               \tag{3}
\]
Here \(\log^+ v=\max(0,\log v)\). At the limiting choices \(\mu=\tau T,\ s_1=T,\ \beta=1,\ a'=a,\ \alpha_-=\tau\) the gap is strictly positive even at \(s=T\) and its minimum on \([R,T]\) occurs at \(T\), by differentiation. On \([r_0,R]\) it is strictly positive as well. Compactness permits the choices in the stated order.

Require also
\[
 \begin{split}
  \alpha_+ s_1-\alpha_- T&<\mu\log(s_1/T),\\
  \alpha_+ r_1-\alpha_- r_0&<\mu\log(r_1/r_0).
 \end{split}                                                      \tag{4}
\]
Both have strict slack at \(\alpha_\pm=\tau\) since \(\mu>\tau s_1\). Only after choosing \(s_1\) do we fix the two slopes. Pick an open angular interval about \(i\) where \(\tau\Im\nu>\alpha_-\) for each unit direction \(\nu\). The opening can be fixed independently of all later choices of directional accuracy.

Take a positive integer \(X\) tending to infinity, \(m=\lfloor\mu X\rfloor\), and for \(1\le x=1+k\le X\) set
\[
   P_{x,X}(t)=\sum_{j=1}^m S_{j,k}\frac{t^{j-1}}{(j-1)!}.
\]
Truncation occurs in the same degree at every site. For \(s=|t|\) define
\[
 W_\alpha(x,s)=
    \exp\{\alpha s x+(\beta X-x)_+(\alpha s-a')_+\}.               \tag{5}
\]
For nonnegative \(s_i\) summing to \(s\), the product of the corresponding weights is at most \(W_\alpha(x,s)\) because \(\sum_i (v_i-a')_+\le(\sum_i v_i-a')_+\) for \(v_i\ge0\). For \(s\ge r_0\), \(\alpha_-\le\alpha\le\alpha_+\), one has
\[
   \log W_\alpha(x,s)
       =a'x+\max(x,\beta X)(\alpha s-a'), \qquad
   W_\alpha(x+1,s)\ge e^{a'} W_\alpha(x,s).                        \tag{6}
\]
The target site has \(W_\alpha(X,s)=e^{\alpha s X}\). The extra weight at small sites will absorb the cost of a truncated series beyond \(R\).

## 2. A radial estimate and the truncation residual

We first claim uniformly for \(0<s\le s_1\) and all angles
\[
          \|P_{x,X}(t)\|\le C s^{-1/2} W_{\alpha_+}(x,s).        \tag{7}
\]
For \(s\le r_0\) take \(\lambda>1\) and \(\theta>\tau\) so that \(\lambda r_0<R\), \(\lambda\theta<\alpha_+\). By the wedge bound of Theorem 119 on finitely many angles and its short-wedge bound at the origin,
\[
         \sup_{|u|=\lambda s}\|U_k(u)\|
                  \le C s^{-1/2}e^{\theta\lambda sx},
          \qquad U_k=\mathcal B S_k .
\]
At each angle use a slope strictly above its directional requirement and below \(\theta\). Cauchy and the geometric sum of \(\lambda^{-j}\) give (7) for all partial sums.

For \(r_0\le s\le s_1\), the uniform estimate at the end of Section 489 implies for each fixed \(\eta>0\)
\[
 \|S_{j,k}\|\le C_\eta e^{\eta j}
       \left((\tau x)^j+ e^{a x}(j/(\mathrm e R))^j\right).
\]
The two terms are only upper bounds, also valid outside the region where that second expression determines the rate. Summing through \(m\), and using \(j!\ge(j/\mathrm e)^j\), gives
\[
 \|P_{x,X}(t)\|\le C'_\eta(1+X)^2 e^{\eta m}
       \left(e^{\tau s x}+e^{a x+m\log^+(s/R)}\right).
\]
The first exponent is below \(\log W_{\alpha_+}\) by a fixed positive multiple of \(X\). For \(x\ge\beta X\) use \((\alpha_+-\tau)sx\), and for \(x<\beta X\) use (6) and \(\tau r_0>a'\). The second exponent has the same strict improvement by (3) and (6). Take \(\eta\) sufficiently small and absorb the polynomial. This proves (7).

Use the forward Borel equation of [AllWeights108.md, Part 3](AllWeights108.md) with \(U_k\) replaced by \(P_{x,X}\). Denote its entire right side by
\[
   Y_{x,X}=P_k^{-1}P_{x,X}+b_k+\mathcal N_k(1,P_{x,X})
\]
where \(P_k\) is the critical backward Jacobian and \(\mathcal N_k\) is the sum of convolutions of at least two slots. The initial Taylor coefficients through degree \(m-1\) are exactly \(P_{x+1,X}\), since inverse Borel degree \(j\) contributes degree \(j-1\) and a product of \(p\) positive slots gains \(p-1\) from the simplex. Thus
\[
                P_{x+1,X}=Y_{x,X}-E_{x,X},
                 \qquad E_{x,X}=[t^{\ge m}]Y_{x,X}.             \tag{8}
\]
For every fixed \(X,x\), the polynomial inputs are bounded on compact disks. The analytic multilinear coefficients have a geometric majorant and the simplex volume contributes \(1/(p-1)!\), proving entire convergence. Uniformly on \(|t|=s_1\) use (7) in every slot, including the constant mesh slot, and the product property of (5). The majorant of the \(p\)-linear term after division by \(W_{\alpha_+}(x,s_1)\) is
\[
  C_0 C_1^p s_1^{p/2-1}\frac{\Gamma(1/2)^p}{\Gamma(p/2)}
\]
by the simplex integral. Its sum is finite independently of \(x,X\). This proves a bound \(C W_{\alpha_+}(x,s_1)\) for \(Y_{x,X}\). By Cauchy,
\[
 \|E_{x,X}(t)\|
 \le C' (s/s_1)^m W_{\alpha_+}(x,s_1)
 \le C''e^{-\kappa X} W_\alpha(x,s)
 \quad(r_0\le s\le T,\ \alpha_-\le\alpha\le\alpha_+).           \tag{9}
\]
For the last inequality use (6). The logarithmic cost of the weight ratio is at most \(X(\alpha_+s_1-\alpha_-s)\). The difference \(\mu\log(s_1/s)-(\alpha_+s_1-\alpha_-s)\) decreases up to \(T\), and is positive there by (4). Taking the floor of \(\mu X\) costs only a bounded factor on the stated compact interval.

## 3. The directional estimate

Fix a unit direction \(\nu\) in the chosen open interval and take \(\tau\Im\nu<\alpha<\alpha_+\). On a sufficiently small angular neighborhood of \(\nu\) we claim
\[
       \|P_{x,X}(t)\|\le C s^{-1/2} W_\alpha(x,s)
                                      \qquad(0<s\le T).           \tag{10}
\]
For \(0<s\le r_0\) the full transform satisfies the corresponding bound without the extra factor in (5) by [Theorem 119](../paper/Weights108.tex). Its tail starting at degree \(m\) is bounded by \(C(s/r_1)^m e^{\alpha_+r_1 x}\) using the uniform full radial estimate on \(|t|=r_1\) at slope \(\alpha_+\). For large \(X\) the logarithm of the ratio to \(e^{\alpha_- s x}\) increases up to \(r_0\) since \(m/r_0>\alpha_- X\). At \(r_0\) the floor costs a fixed factor and the second inequality of (4) gives an exponentially small ratio. This proves the initial estimate, with uniform control even as \(s\downarrow0\).

At the first site \(x=1\) the bound (10) through \(T\) follows directly for \(s\ge r_0\) by (3) and the radial estimate before absorbing \(e^{\eta m}\) in Part 2. Indeed the spatial exponential \(e^{\tau s x}\) is bounded there, while \(\log W_\alpha(1,s)\) grows at least as a fixed positive multiple of \(X\). The term \(a+m\log^+(s/R)\) has strict slack by (3).

For \(s\ge r_0\) the linear recurrence with matrices \(P_k^{-1}\) and forcing at \(x\), weighted by (5), has uniformly bounded gain by (6). In the equilibrium eigenbasis the norms are eventually at most \(e^{(a+a')/2}<e^{a'}\). Sum the resulting geometric series after the fixed initial steps. No truncation-dependent constants enter.

Suppose (10) holds through \(r\ge r_0\). For \(r\le s\le\min(r+d,T)\) with \(0<d<r_0/8\), split the convolution simplex at the fraction \(1-2d/r\). If every fraction is below this threshold, all slot radii are \(\le r\), so the weighted simplex bound from Part 2 applies with the current constant. Otherwise there is only one larger slot and all remaining lengths total at most \(3d\). The \(p-1\) short slots give a kernel bounded by \(C u^{-1/2}W_\alpha(x,u)\), \(0<u\le 3d\), using the same simplex sum with the factor \(p\) for choices and the initial bound (10) through \(r_0\). In the large slot the part of length at most \(r\) is known, as is the constant mesh slot. The remaining term in weighted units is bounded by \(2C\sqrt{3d}\,M_X\) where \(M_X\) is the supremum of the norm divided by \(W_\alpha(x,s)\) over the new range up to site \(X\). This is finite for each \(X\). Applying the linear estimate to (8) with (9) yields
\[
                  M_X\le C_r+C_2\sqrt d\,M_X .
\]
The constant \(C_2\) uses only the initial short range and the fixed linear gap. Choose \(d\) once and absorb. A finite number of intervals proves (10) through \(T\), with constants independent of \(X\). This argument requires only estimates on the original radii and no separate continuation of the full transform past \(R\).

## 4. The indicator of the truncated transform

At \(x=X\), (10) and a finite angular cover give
\[
    \limsup_{X\to\infty}\left(X^{-1}\log|L P_{X,X}(t)|
                                       -\tau\Im t\right)\le0     \tag{11}
\]
uniformly on compact subsets of the open wedge of Part 1 through \(|t|<T\), away from zero. More explicitly, for any positive desired slack take \(\alpha\) close enough to \(\tau\Im\nu\) at each center and shrink its angular neighborhood. The fixed angular interval in Part 1 remains the domain for every such choice.

No subsequence can have a uniform strict deficit on a nonempty disk compactly inside this wedge. Indeed by the subharmonic argument of Section 464 a strict deficit propagates throughout the connected wedge since the comparison function \(\tau\Im t\) is harmonic there. On a smaller disk with \(|t|<r_0\) the error from truncation in Part 3 is exponentially small even relative to \(e^{\tau X\Im t}\), by using \(\alpha_-\) in the error estimate. The strict deficit would therefore hold for \(L U_{X-1}\) on the same subsequence. This contradicts the logarithmic limit in Theorem 119. Equivalently one can use the area-mean argument of Section 468 to get local integral convergence to \(\tau\Im t\) for this sequence of polynomials on the wedge.

## 5. Recovering the missing coefficient rates

Take \(q_c<q<1/(\tau R)\), and in Part 1 choose \(T>1/(\tau q)\). Write \(s_*=1/(\tau q)\) and \(u_*=1/q\). For every \(1\le j\le m\) one has \(X/j\ge1/\mu>q_c\). Hence Section 489 gives
\[
             |L S_{j,X-1}|\le C_\eta e^{\eta j}(\tau X)^j           \tag{12}
\]
for every fixed \(\eta>0\). Suppose \(l_{LS}(q)<J(q)\). Stirling and the definition of the local rate then replace \(e^{\eta j}\) in (12) by \(e^{-\delta j}\), for some \(\delta>0\), on a fixed neighborhood of \(j/X=u_*\) for all large \(X\). This neighborhood is strictly inside \((0,\mu)\).

At \(s=|t|\) close to \(s_*\), Stirling bounds a single summand in \(L P_{X,X}\) by a polynomial in \(X\) times the exponential of \(X\) times
\[
            u(1+\log(\tau s/u))+\eta u,\qquad u=j/X ,
\]
with \(-\delta u\) in place of \(+\eta u\) on that neighborhood. Use the continuous value zero at \(u=0\). At \(s=s_*\) the expression without the error term has a unique maximum \(\tau s_*\) at \(u_*\) on \([0,\mu]\). Thus the strict improvement near \(u_*\) and sufficiently small \(\eta\) elsewhere give a fixed strict loss on the entire compact interval. By continuity the loss persists relative to \(\tau\Im t\) on a disk about \(i s_*\). Summing only \(O(X)\) terms leaves a strict deficit, contradicting Part 4. This proves (1) for every fixed nonzero row and therefore for the vector as well. In fact a deficit over this same neighborhood along any subsequence of target sites is impossible by the identical argument.

For (2) use Section 495. At every \(q>0\) the subtracted term \(Lt_k\Omega_j\) has local rate \(1/H_*\), including the exceptional row by the differentiated quadratic prefix. Unequal rates separate. The function in (1) is continuous and strictly increasing, so at equality use neighboring unequal rates and diagonal selection. At zero use the fixed observations and the upper bounds in Theorem 119.

## Implication for the physical problem

At every positive ratio the omitted array now has a completely specified local root rate in terms of two fixed-position radii. A strict excess over (1) would identify a finite physical Borel radius and prove ordinary divergence. If \(H_*\ge R\), these rates agree everywhere regardless of whether the physical power series has positive ordinary radius. Thus the complete spatial law, even for each fixed scalar observation, cannot by itself locate a physical singularity. The polynomial construction used here avoids one potential mistake in that inference. Its indicator continues beyond a possible finite radius of the fixed-site functions because the polynomials are truncated at a growing spatial position.
