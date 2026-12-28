# Norm tests at the transition

Theorem 143 survives review. The rational scale check needed an extra inequality, supplied below. The same argument admits a larger threshold and considerably less expensive weights on the first modes. The improvements here are **sufficient tests**. Their left sides still involve the physical solution.

The references by line number point to [Onset114.tex](../paper/Onset114.tex) and [compare114.py](../computations/compare114.py). Run `python -B norm115.py` from this edition's root to reproduce [the exact comparisons](../computations/norm115.log). The [checker](../computations/norm115.py) needs only the standard library and the original [fixed amplitudes](../computations/diag114-34.txt). Its coarse endpoint brackets use [endpoint111.log](../computations/endpoint111.log). The proof takes the certified bounds there and the asymptotic of Theorem 136 as inputs.

## 1. Audit of the original argument

**109–118.** Write \(A=2\pi^2,\ R=.202895118378028313,\ C=.0485\). For \(n\ge35,\ m=n-2\), put \(w_n=A^{n-1}/m!\) and
\[
 h_{n,j}=-(-1)^jl_j-(-1)^nr_j,\qquad
 U_n=w_n F_n=\frac{h_{n,0}}{\pi}+
      \sum_{j=1}^{33}\frac{2^j\pi^{2j-1}h_{n,j}}{(m)_{\underline j}},
 \qquad G_n=C R^{-n} n^{-3/2}.
\]
Here \((m)_{\underline j}=m!/(m-j)!\). The decimal amplitudes are constants. Both parities have \(h_{n,j}>0\) for all 34 terms. No knowledge of the accuracy of these fitted numbers as physical jets is used.

**120–133.** With \(x_n=(-1)^n B_n\), the error \(E_n=F_n-G_n-x_n\) has the adverse sign when negative at 229 and positive later. The first estimate gives \(x_{229}\le1.09F_{229}-.91G_{229}<0\). The next two require \(F_n/G_n>13/7,31/9\), respectively. The remaining test needs \(F_n/G_n>7\). At 233 alone the weaker bound requires \(F_{233}/G_{233}>19\). These strict inequalities follow from `compare114.py`. Its squared ratio comparison has the correct monotonicity since every power of \(\pi\) in \(F_n\) is negative. From \(n=230\) each summand of \(F_n/G_n\) grows by
\[
 \frac{(n-1-j)R}{A}\frac{h_{n+1,j}}{h_{n,j}}
                   \left(\frac{n+1}{n}\right)^{3/2}>2.
\]
The check uses both parities and the least possible \(n-1-j\) on that range. A positive \(x_{233}\) excludes a least index of 234 even if later signs are unknown. If all later signs were positive, the least index would be at most 233. Otherwise it would exceed 234.

**136–149.** Put
\[
 b=L-K,\quad \Delta_n=L+(-1)^nK-h_{n,0}/\pi,\quad
 \widehat M_n=F_n-G_n+\Delta_n/w_n,\qquad
 D(z)=\frac{d}{dz}\left[-B_\epsilon(-Az)-
       \sum_{n\ge35}\widehat M_n\frac{A^{n-1}z^{n-1}}{(n-1)!}\right].
\]
The bounds \(241.725<K<241.726,\ 4503064022.213<L<4503064022.215\) already suffice for \(|\Delta_n|<1\). Matching the leading amplitudes **exactly** is essential. Any nonzero residual on either parity leaves a nonsummable square tail. The negative argument and outer minus give \(-(-1)^{n-1}=(-1)^n\). Differentiation changes the factorial from \((n-1)!\) to \(m!\) and the degree from \(n-1\) to \(m\). Consequently
\[
 d_m=[z^m]D=w_n(x_n-\widehat M_n),\qquad m\ge33.
\]

**151–156.** Theorem 136 gives \(w_n x_n=L+(-1)^n K+O(1/n)\). Each of the 33 nonconstant rational terms is \(O(1/n)\) or smaller, and \(w_n G_n\) decays faster than any inverse power by the ratio test. Thus \(d_m=O(1/m)\). Square summability implies \(D\in H^2\) by Parseval on interior circles and monotone convergence. The norm uses angular measure \(d\theta/(2\pi)\). For \(\mathcal P_j\) the polynomials of degree at most \(j\), the squared distance is exactly \(\sum_{m>j}|d_m|^2\). Degrees 226 and 230 therefore keep the modes at 229 and 233 respectively.

**158–162.** Lines 37–38 of `compare114.py` use a single lower endpoint \(p<\pi\) in \(U_n\). Its zeroth term decreases with \(\pi\). With \(p<\pi<q\) from `norm115.py`, an unconditional lower bound is
\[
 \frac{h_{n,0}}q+\sum_{j=1}^{33}
           \frac{2^jp^{2j-1}h_{n,j}}{(m)_{\underline j}} .
\]
This mixed bound passes the original strict thresholds. The single endpoint also works on the finite range \(229\le n\le235\) because \(2p^2 h_{n,1}>m h_{n,0}\). The derivative of the linear term outweighs the negative derivative of the zeroth term, and all other derivatives are positive. That justification must not be extrapolated to arbitrarily large \(m\). For \(n\ge236\) the original argument correctly keeps just \(h_{n,0}/q\) and uses six or more doublings. All stated margins absorb the unit correction. The rational \(\pi\) enclosure follows by alternating partial sums in \(16\arctan(1/5)-4\arctan(1/239)=\pi\).

**164.** The distances were left open. The diagonal tests below put tighter bounds on how accurately one must control the solution. They do not give that control.

## 2. Sharp threshold and bounded rational operators

For \(m=n-2\ge227\) define
\[
 H_n=w_n G_n/b,\quad c_{n,j}=2^j\pi^{2j-1}h_{n,j}/b,\qquad
 v_n=\frac{w_n\widehat M_n}{b}
    =\frac{L+(-1)^nK}{b}+\sum_{j=1}^{33}
       \frac{c_{n,j}}{(m)_{\underline j}}-H_n .
\]
Let \(T\) act diagonally on the quotient \(H^2/\mathcal P_{226}\), with multiplier \(t_m\). Extend it by zero on removed modes if an operator on all of \(H^2\) is desired. Each of the following choices gives the implication
\[
 \boxed{\quad \operatorname{dist}_{H^2}(TD,\mathcal P_{226})\le b
        \quad\Longrightarrow\quad N_{\rm alt}=230 .\quad}
\]

| Operator | \(t_m\), for \(m\ge227\) |
|---|---|
| Identity | \(1\) |
| Square | \(r_{108}(m)\), where \(r_c(m)=((m-c)/(m+c))^2\) |
| Fifth power | \(f_{115}(m)\), where \(f_c(m)=(m/(m+c))^5\) |
| Corrected square | \(1/8\) at 227, then \(r_{138}(m)\) |
| Three dilations | \(t_m^*\) of Part 3 |

Indeed in every case \(v_{229}<0,\ v_n>0\) for \(n\ge230\), and \(t_m|v_n|>1\). Hence \(|d_m|\le b/t_m<b|v_n|\), which forces the desired strict signs. Even the closed ball works. In particular the original unweighted threshold \(4.4\cdot10^9\) can be increased to \(b>4503063780\).

The first rational multipliers are simple radial integrals. With \(\Theta=z\,d/dz\), one has \((\Theta+c)^{-1}g=\int_0^1 u^{c-1}g(uz)\,du\) for \(c>0\). Use \(I-2c(\Theta+c)^{-1}\) twice for the square or \(I-c(\Theta+c)^{-1}\) five times for the fifth power. Both are contractions on \(H^2\), as their diagonals show. The corrected square changes one mode.

**Finite comparison.** The checker encloses \(H_n\) by integer square roots of outward bounds on
\[
 H_n^2=\frac{1}{n^3}
 \left(\frac{(2\pi^2)^{n-1} C}{b\,m!\, R^n}\right)^2 .
\]
It uses rational arithmetic on the other terms, cancelling the odd constant to 1 and writing the even constant as \(1+2K/b\) before bounding. All the required inequalities through 243 are strict. In particular
\[
 -8.05858<v_{229}<-8.05857,\qquad
 16.97576<v_{230}<16.97577.
\]
For the separate test excluding 234, the strict distance budget at degree 230 can be taken as \(b v_{233}\), between \(145357532000\) and \(145357533000\). At equality a zero at 233 is possible.

**Infinite comparison.** For \(j=1,\dots,33\), take the integer
\[
 a_j=\left\lfloor \min_{n\in\{230,231\}}
 \frac{2^j p^{2j-1} h_{n,j}}{4503064022.215-241.725}\right\rfloor ,
 \qquad W(m)=1+\sum_{j=1}^{33}\frac{a_j}{(m)_{\underline j}} .
\]
Both parities satisfy \(0<a_j\le c_{n,j}<1.001 a_j\), \(a_1=577\), and
\[
 W(m)\le v_n+H_n<1.001 W(m).
\]
For all \(n\ge229\),
\[
 \frac{H_{n+1}}{H_n}=\frac{A}{R(n-1)}
                   \left(\frac{n}{n+1}\right)^{3/2}<.43 .
\]
Since \(238H_{240}<1\), also \(m H_n<1\) for \(n\ge240\). It follows that
\[
 v_n>1+\frac{576}{m}+\sum_{j=2}^{33}\frac{a_j}{m^j}.
\]
The first five coefficients of this bound beyond the constant strictly dominate those of \((1+115/m)^5\). For the square set \(u=138/m\le\rho=138/238\). Use
\[
 \frac{1}{r_{138}(m)}=1+4\sum_{j=1}^\infty j u^j,\qquad
 4\sum_{j\ge8}j u^j\le4u^8
     \left(\frac8{1-\rho}+\frac{\rho}{(1-\rho)^2}\right)<90u^8 .
\]
The first seven coefficients are strictly dominated, and \(a_8>90\cdot138^8\). This proves all the elementary multiplier claims since \(r_{108}>r_{138}\) on this range. Keeping \(a_1\) intact gives the useful extra estimate
\[
 W(m)>\frac{1}{r_{138}(m)}+\frac{25}{m}\qquad(m\ge238).
\]

**Optimality in these families.** Among nonnegative integer parameters the square fails at 229 already for \(c=109\), and the corrected square fails at 230 for \(c=139\). Increasing \(c\) up to the tested mode decreases that response. Any larger integer \(c\) kills its own mode. On odd \(n\), \(v_n f_c(m)=1+(c_{n,1}-5c)/m+O(m^{-2})\), with \(c_{n,1}<580\). Thus every integer \(c\ge116\) eventually fails for the fifth power. Failure here means a diagonal comparison below 1, so that a residual concentrated in one mode can defeat the norm implication in the unrestricted class.

For each listed operator \(t_m\to1\) and \(v_n\to1\) on odd \(n\). No larger radius than \(b\) suffices for arbitrary \(H^2\) residuals. To see this, put \(d_m=-b v_n\) at one sufficiently high odd order and set all other retained coefficients to zero. The corresponding \(x_n\) vanishes and the cost tends to \(b\). At degree 230 the same example with \(n=233\) puts the least index exactly at 234 and has cost \(b v_{233}\). These are sharp thresholds for the norm information alone. Such residuals are not asserted to come from the physical recurrence.

## 3. A filter within 0.3 percent of the individual margins

Put \(k=m-227\). Define
\[
 S_k=1.52(2/5)^k+.1(1/2)^k+
       (1.96+44.44k+92k(k-1))(1/100)^k,\qquad
 t_m^*=\frac{1+S_k}{W(m)} .
\]
This is a rational multiplier in the Euler operator composed with a sum of dilations and their derivatives. For a representative with no modes below 227, factor out \(z^{227}\). On the remaining series \(k\) is the Euler eigenvalue, and \(\rho^k\) is dilation by \(\rho\). The polynomial in \(k\) is applied after the last dilation, giving a bounded operator since \(k^2 100^{-k}\) is bounded. On the same space \(1/W(k+227)\) is a bounded rational multiplier with no poles at the relevant integers. The construction needs no distinguished high coefficient supplied separately.

For every \(m\ge227\),
\[
 1<t_m^* |v_{m+2}|<1.003 .
\]
Thus its allowed error for an individual mode exceeds \(1/1.003\) times the largest possible symmetric error before a sign can be lost. It also has smaller weights than the corrected square at every retained mode. These are statements about the weights. There remains a square sum over all errors.

The finite checks cover \(229\le n\le243\). For \(n\ge244\) consecutive summands of \(W\) have ratios \((m+1-j)/(m+1)\) as \(m\) increases. Including the constant as \(j=0\), the smallest ratio is \((n-34)/(n-1)\). Consequently \(Y_n=H_n/W(m)\) satisfies
\[
 \frac{Y_{n+1}}{Y_n}<\frac{A}{R(n-34)}<\frac12.
\]
The check at \(n=244\) is \((10\cdot 2^{15}+1)H_{244}<W(242)\). As \(Y\) decreases, the ratio of consecutive \(Y/(1-Y)\) is even smaller. This proves
\[
 \frac{H_n}{W(m)-H_n}<.1\cdot 2^{-k}\le S_k.
\]
The start at 244 matters. At 243 the single term \(.1\cdot 2^{-k}\) would be too small. Now \((1+S_k)(W-H_n)>W\) proves the strict lower comparison. For the upper comparison \(v_n<1.001W\) and \(S_k\le S_{15}<.00002\). In fact \(S_{k+1}\le S_k/2\) for \(k\ge15\) by comparing each nonnegative term. Thus \(m S_k/r_{138}(m)\) is decreasing and its initial value at \(m=242\) is below 25. The extra estimate at the end of Part 2 gives \(t_m^*<r_{138}(m)\), completing the proof.

## 4. How much geometric uncertainty can the tests absorb?

As a sensitivity experiment suppose the entire high residual arose from changing \(G_n\) to \((1+\delta_n)G_n\) with \(|\delta_n|\le\delta\). The largest guaranteed relative perturbation for the norm test is then
\[
 \delta_T=\left(\sum_{n\ge229}t_{n-2}^2 H_n^2\right)^{-1/2}.
\]
The checker encloses the first 14 terms explicitly. From 243 the omitted squared norm is bounded by \(4H_{243}^2/3\) since \(t_m\le1\) and \(H_{n+1}/H_n<1/2\). The following are rigorous intervals for this experiment.

| Choice | Lower bound on \(\delta_T\) | Upper bound |
|---|---:|---:|
| Identity | .02017 | .02018 |
| Square | .15953 | .15954 |
| Fifth power | .15638 | .15639 |
| Corrected square | .17377 | .17378 |
| Three dilations | .17535 | .17536 |

The last test therefore allows more than eight times the original unweighted relative error in this direction. More generally, for a decomposition \(d_{n-2}/b=-\delta_n H_n+e_{n-2}\) it is enough that \(\delta/\delta_T+\|Te\|_2\le1\), by the triangle inequality. No decomposition with these physical bounds is yet certified. An independent bound on the remaining analytic contribution is essential.
