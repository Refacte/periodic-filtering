# Sharp uniform offsets for a single septic pole

This applies to the cap equality in Theorem 4. The estimates for the error and cost in that theorem have their own hypotheses. The extended cap range alone does not extend those estimates.

Take any positive amplitude \(a\), rate \(\lambda>0\), integer window length \(k\ge1\), and
\[
 p(x)=a e^{-\lambda x} F((x-4k)/k).
\]
The clamped septic \(F\) is zero for \(v\le0\), equals one for \(v\ge1\), and on \([0,1]\) equals
\(v^4(1+4u+10u^2+20u^3)\) with \(u=1-v\).
Set \(h(s)=1-|1-s|\) on \([0,2]\). Define
\[
 L_n(\lambda)=\int_0^2 h(s)e^{\lambda s}(1-s/n)_+^4\,ds,\qquad
 R(\lambda)=\left(\frac{1-e^{-\lambda}}{\lambda}\right)^2.
\]
Here \(n\) is a positive integer and \(x_+=\max(x,0)\).

**Claim.** Let \(\lambda_2\) be the unique positive solution of \(L_2(\lambda)=3/16\), and \(\lambda_*\) the unique positive solution of \(R(\lambda)=3/16\). The least positive integer offset \(N\) ensuring the nominal height \(3p(j)/32\) for every \(k\ge1\) and every \(j\ge4k+N\) is

| Rate | Least offset |
| --- | --- |
| \(0<\lambda<\lambda_2\) | 3 |
| \(\lambda_2\le\lambda\le\lambda_*\) | 2 |
| \(\lambda_*<\lambda\) | No finite offset |

The answer is unchanged if one requires this only for all sufficiently large \(k\). The threshold values are included exactly as shown. A tie in the minimum counts as equality of height.

**Proof.** At \(j=4k+n\) with \(n\ge1\), \(p(j)>0\). The two adjacent hat masses divided by \(p(j)\) are
\[
 A_{k,n}=\int_0^2 h(s)e^{\lambda s}
       \frac{F((n-s)/k)}{F(n/k)}\,ds,\qquad
 B_{k,n}=\int_0^2 h(s)e^{-\lambda s}
       \frac{F((n+s)/k)}{F(n/k)}\,ds.
\]
The cap equals the nominal height if and only if both expressions are at least \(3/16\). Since \(F\) is nondecreasing, \(B_{k,n}\ge R(\lambda)\), with equality whenever \(n\ge k\). Indeed \(h\) is the convolution of two unit-interval indicators, so its Laplace transform is the square above. Thus if \(R(\lambda)<3/16\), clipping is strict for every \(j\ge5k\).

For \(v>0\), \(F(v)/v^4\) decreases by the displayed polynomial on \((0,1]\) and by \(v^{-4}\) on \([1,\infty)\). This gives \(A_{k,n}\ge L_n(\lambda)\) including the zero portion \(s\ge n\). For each fixed \(n\), the ratio in \(A_{k,n}\) tends pointwise to \((1-s/n)_+^4\) as \(k\to\infty\), because the polynomial factor tends to \(35\) in both numerator and denominator when \(s<n\). The integrand is bounded by \(h(s)e^{2\lambda}\). Dominated convergence therefore gives \(\lim_{k\to\infty} A_{k,n}=L_n(\lambda)\).

Consequently the desired uniform statement for offset \(N\) is equivalent to the two scalar inequalities \(R(\lambda)\ge3/16\) and \(L_N(\lambda)\ge3/16\). Sufficiency follows by monotonicity of \(L_n\) in \(n\). Necessity follows by taking \(n\ge\max(k,N)\) on the right and \(n=N\), \(k\to\infty\) on the left. A strict failure on the left persists for every sufficiently large \(k\).

The integral representations make \(L_n\) continuous and strictly increasing and \(R\) continuous and strictly decreasing. Integration of polynomials gives
\[
 L_1(0)=1/30,\quad L_1'(0)=1/105,\quad L_2(0)=31/240,\quad
 L_2'(0)=17/240,\quad L_3(0)=301/1215.
\]
The chord \(e^{2s}\le1+(e^2-1)s\) on \([0,1]\) gives \(L_1(2)\le1/30+(e^2-1)/105<3/16\) using \(e<3\). Also \(L_2(1)\ge L_2(0)+L_2'(0)=1/5\) using \(e^s\ge1+s\), whereas \(L_2(0)<3/16<L_3(0)\). Finally \(R(1)>1/4\) and \(R(2)<3/16\) follow from \(2<e<2.72\). For the latter bound, sum through degree five and bound the remainder by \((1/720)/(1-1/7)\). Hence \(0<\lambda_2<1<\lambda_*<2\), proving the table.

## Rational verification

Running `python -B paper/offsets.py` with standard Python 3.10 or later and assertions enabled gives
\[
 0.645361258310192<\lambda_2<0.645361258310193,\qquad
 1.995424221296694<\lambda_*<1.995424221296695.
\]
All comparisons use fractions of integers. Each exponential is expanded through degree \(D=32\). For any argument in \([0,z]\), \(z<D+2\), the tail lies between zero and
\[
 T(z)=\frac{z^{D+1}}{(D+1)!}\frac{1}{1-z/(D+2)}
\]
by comparison of consecutive terms. For \(R\), apply the increasing map \(y\mapsto((1-1/y)/\lambda)^2\) to the endpoints enclosing \(e^\lambda\) in \(y\ge1\). For \(L_n\), integrate the expansion exactly and bound the remainder by \(L_n(0)T(\min(n,2)\lambda)\). The moments of \(h\) on \([0,\min(n,2)]\) of order \(r\) are \(1/(r+2)\) for \(n=1\) and \((2^{r+2}-2)/((r+1)(r+2))\) otherwise. Binomial expansion incorporates the fourth power. The printed integral enclosures round outward, and the comparisons in the search use the underlying rational endpoints.

## Scope of formal verification

`Periodic.CapTable.table` proves the entire uniform classification above for every integer lower cutoff \(N_0\ge1\) on \(k\) and every requested integer offset \(n\ge0\). It uses `Periodic.CapTwo.left` for \(L_2\) in the equivalent translated coordinate \(x=2-s\), integrating \(e^{\lambda(2-x)}(x/2)^4\) against the unit hat at one. The formal proof uses explicit finite inequalities in place of dominated convergence. `Periodic.CapTwo.fails` gives strict clipping at \(j=4k+2\) whenever \(k\ge2\) and \(k(35-35 L_2(\lambda)(16/3))>168\). For offset one, `Periodic.CapOne.fails` proves strict clipping at \(j=4k+1\) for \(k\ge12\), \(\lambda\le2\).

`Periodic.CapRange.exact_range` allows every positive real window length in the right-threshold statement for offset three. It also proves strict clipping at every \(j\ge5k\) above the upper threshold. Lean also proves \(3/10<\lambda_2\le14/17\) in CapSlow and \(1.99541<\lambda_*<1.99543\). The narrower decimal intervals have separate rational certificates in the Python script.
