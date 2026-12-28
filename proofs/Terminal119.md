# Recovering signed terminal coefficients of the selected orbit

[Two full tables](../computations/recover119.log) · [Site arithmetic](../computations/recover119.py) · [Uniform test](../computations/family119.py) · [Uniform results](../computations/family119.log) · [Position bound](Rebase119.md)

## 1. Exact meaning of the numbers

Let \(X_m=(A_m,T_m)\) denote the physical state with the width expressed as its excess, at the selected stationary position. Here the subscript is a site, not a spatial Taylor degree. Let \(Y(\epsilon)\) be the actual position through mesh degree 229, and \(y(\epsilon)\) the trial position stored by the trajectory factory. The coefficient tables are
\[
 [t^k]X_m((2\pi/m)t),\qquad 0\le k\le229,\quad m=13100,\ 21000.
\]
This uses the real physical mesh \(\epsilon\), without the sign change of the coefficient gauge. For the uniform statements put
\[
 Z_{m,k}=(-1)^m\sqrt m\,[t^k]X_m((2\pi/m)t).
\]
Only the finite jets are evaluated. There is no analytic convergence assumption on the infinite formal series of positions or physical states.

The extended fold calculation supplies \(\|Y-y\|_{2^{-11}}\le10^{-36}\) and \(\|y\|_{2^{-11}}<2\). At 21000 one may instead use the previous \(\|Y-y\|_{2^{-12}}<1.61\cdot10^{-50}\), without the new fold calculation. The exact position polynomial can be substituted at every site. The infinite-end identification is a separate input. At site \(m\) the 641 chart differs from the selected solution in **physical components** by at most \(3W_m\) at radius \(a_m=2450/(4096m)\) from Theorem 170. In the normalized coefficients its cost is at most
\[
 3\sqrt m\,W_m(2\pi\,4096/2450)^{229}.
\]
This is below \(3.02\cdot10^{-113}\) at 13100 and decreases with \(m\). It is the only place where the infinite tube is converted to a coefficient estimate. In particular the small spatial chart used for the actual arithmetic is not itself asserted to have the required contact order at infinity.

## 2. A second radius used only for a scalar analytic comparison

Set \(q=1/m,\ \rho=5/m,\ V=v/m,\ z=mhV,\ E(z)=(e^z-1)/z\) with its removable value. The time equation becomes
\[
 V=1+qY+\sigma q\{\log m+\log V+\log E(-z)\},
 \qquad s=(-1)^m(m V E(z))^{-1/2}.
\]
Use scalar complex variables \(|\epsilon|\le\rho,\ |V-1|\le.005\). Then \(|z|<5.04<2\pi\). All branches are continued from the scalar values at zero. For this disk
\[
 |E(z)^{-1}|<8,\qquad |\log E(-z)|<16.
\]
For \(|\Re z|\ge1\), bound \(|e^z-1|\) from below by \(1-e^{-1}\). For \(|\Re z|\le1\), write \(z/2=x+iy\). Use \(|\sinh(x+iy)|^2=\sinh^2 x+\sin^2 y\) and \(\sin |y|/|y|\ge\sin(2.52)/2.52\). Thus the reciprocal costs at most \(e^{1/2}2.52/\sin(2.52)<8\). For the logarithm up to radius one, the Taylor series costs at most \(-\log(3-\mathrm e)\). Beyond one integrate the derivative \((1/E(z)-1)/z\) along the radius, at cost at most \(9\log(5.04)\).

The exact analytic \(\sigma\) and its retained Taylor polynomial have modulus below two. The time map sends the .005 ball strictly inside itself since
\[
 3+2(\log m-\log(.995)+16)<.005m.
\]
The left side divided by \(m\) decreases. Its derivative in \(V\) has modulus at most \(16/(.995m)<.002\). Thus the time is holomorphic on the scalar comparison disk for either input. Moreover \(|s|\le\sqrt{8/(.995m)}<.025\). The chart composition in that disk represents the same finite Taylor jet used in the smaller algebra, by agreement of the constant and uniqueness in each positive slot. We never extend the asserted domain of the infinite orbit to this scalar disk.

## 3. All four sources of error

Replace \(Y,\sigma\) in the time equation by the trial \(y\) and the retained \(\bar\sigma\) through mesh degree 62. If \(d\) bounds the position difference, then
\[
 |v-\bar v|\le\Delta_m=
 \frac{d+2(100\rho)^{63}(\log m-\log(.995)+16)/(1-100\rho)}{.998}.
\]
Use \(\log m-\log(.995)+16<27\) **only** at the two finite sites and at the left endpoint of the uniform comparison. For all larger sites the product with \(m^{-63}\) decreases. The same inequality holds for the displacement from the interpolating endpoint in the \(V\)-ball by convexity. From \(u=vE(hv)\) one has \(ds/dv=-s e^{hv}/(2u)\). Its absolute value is below .002 and after multiplying by \(\sqrt m\) it is below .15, by \(\sqrt m|s|<3\). The derivative of the retained chart on .025 costs less than 500. Use the absolute coefficient sum below one on .026, checked at both sites and implied uniformly by the .034 test in [the new fold](../computations/larger119.py). Indeed \(\max_{n\ge1}n(25/26)^{n-1}/.026<376\), with the maximum at 25 and 26 by consecutive ratios. The elementary Cauchy disk bound from .026 by itself would only give 1000.

For the 641 chart first discard spatial degrees from 270, then the high mesh slots of the remaining chart, at the actual time. Their combined physical error is at most
\[
 D_m=\frac{.207}{1-\rho/.007}\left[
    (|s|/.040)^{270}+(\rho/.007)^{63}\right].
\]
Now change the time in the retained polynomial. Use Cauchy's coefficient estimate on the difference on the scalar disk. After changing the power variable to \(t\) this costs at most
\[
 (D_m+500(.002)\Delta_m)(2\pi/5)^{229}
\]
in each table entry, in addition to the independently converted tube, here without \(\sqrt m\). Even though \(2\pi/5>1\), this loss is small enough. This gives the two radii recorded in the tables, including rounding.

For the uniform assertion retain the factor \(|s|/.040\) also on the mesh tail because every nonzero spatial slot starts at least at degree one. Use
\[
 |s|\le.025\sqrt{13100/m}.
\]
Thus \(\sqrt m D_m\) with that factor restored is bounded by the left endpoint expression computed in [family119](../computations/family119.py). The time contribution in the normalized variables costs at most \(75\Delta_m\). The total normalized error at every index is below \(10^{-11}\). This projection with two distinct radii is crucial. Applying the larger coefficient-extraction factor directly to a uniform error on only the original small disk would lose the signs.

## 4. Pointwise series arithmetic and an independent family calculation

The retained time and chart are evaluated by two methods.

1. **Newton in the truncated ring.** The first routine uses unscaled physical \(v/m\) as a function of \(t\). Compute \(U=(\exp(mhV)-1)/(mh)\) through 229 by retaining the extra log-parameter slot 230, then stripping the common zero and dividing by a series with nonzero constant. The zero is exact. Newton's denominator is \(1-\bar\sigma/(mU)\). At zero mesh the scalar center has residual below \(10^{-305}\). The time contraction puts the true scalar within \(2\cdot10^{-305}\). With that enclosed constant the initial error is divisible by \(t\). After eight Newton steps the exact formal error is divisible by \(t^{256}\). Ball operations enclose these steps. Residual overlap with zero is an additional diagnostic. The powers of \(2^{16}\) for chart coefficients and \(2^{18}\) for the proposal undo the two storage conventions before applying \(2\pi/m\). The same 340-bit dyadic midpoint defines the proposal. Printed intervals are read back and required to enclose the computed balls with the announced radii.
2. **Invariant coefficient boxes.** In the reciprocal-site interval use \(q\), \(d_q=\sqrt q\), and \(-q\log q\) separately with the continuous endpoint at zero. The latter is increasing here. The full interval is covered by eight closed dyadic intervals in \(\sqrt{13100q}\). Precompute
\[
 L(w)=\log E(2\pi w)-2\pi w,\qquad D(w)=E(2\pi w)^{-1/2},
 \qquad e=\sum_{j=1}^{229}(2\pi q)^{j-1}t^j/j.
\]
In the time map use \(L(eV)\), with retained \(y,\bar\sigma\). In the state use \(V^{-1/2}D(eV)\) as the normalized spatial argument. The high powers are computed only on exact zero-constant inputs. The initial iterations produce candidate boxes. Each final test encloses the *image of the entire box* inside itself. The constant projection is inside \(|V_0-1|<.005\). For each fixed parameter, scalar contraction therefore puts the selected constant in that box. At each positive order the map is affine in that slot with slope equal to the scalar derivative at the constant fixed point, of modulus below .002. With all lower values fixed, endpoint inclusion implies containment of the unique solution in the slot. This is [Triangular119](../lean/Triangular119.lean). Higher slots do not enter a lower equation. Thus the proof does not rely on stopping at a visually stable iterate.

Evaluate the truncated chart after dividing out the first spatial power, and multiply back by the normalized argument. This avoids division by \(q\) at zero. For every even \(m\ge13100\) each retained normalized coefficient has its asserted oriented value above \(10^{-5}\) in both components. The full error above leaves a strict margin \(9\cdot10^{-6}\). The same normalization for odd \(m\) reverses the spatial argument in the remaining chart powers. The intervals at odd sites in [the transcript](../computations/family119.log) establish failure of the same rule there, including two changes of the center's normalized coefficient at order 228 along the displayed subsequence. These statements say nothing about monotonicity between those sites.

## 5. What remains to evaluate

The accepted finite cutoff at 21000 uses the full degree-2001 chart at a specified position. The table here is a much less precise, rigorously enclosed evaluation of the **physical** state there. Its accuracy is adequate for those component signs. It does not meet the tolerance in [the finite replacement](OrbitReview119.md). Passing 20 or more correct digits at the remote site through the fold without a directional error estimate would give no valid conclusion at site zero.
