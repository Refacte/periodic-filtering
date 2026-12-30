# A recurrence using short integers

For \(v>0\), start at \(-1\) and iterate \(F_v(x)=x+(x^2+v)/2\). As in Theorem 51 let \(G(v)\) be the limit of \(2^{-s}\log(1+F_v^s(-1))\). We seek a relative enclosure of width \(2^{-b}\) for \(v_*=G^{-1}(t2^{-J})\), where \(J\ge20\), \(b\ge1\) are integers and \(1\le t\le2\) is rational. Put \(H=b+\operatorname{bits}(J)+\operatorname{bits}(t)\). The input length includes both integers of the fraction. Our first objective is to reduce the cost of the polynomial used to cross the long central segment. Our second is to reduce the number of evaluations of the phase map. Sections 4 and 5 give a separate result on interpolation by the periodic corrections.

Write \(\Delta=(x^2+v)/2\). Theorem 52 constructs the unique polynomial \(P\) of weight at most \(m\), zero at \(x=0\), for which
\[
 \mathcal E_v(x)-(P(F_v(x),v)-P(x,v))=\Delta D_m(x,v)
\]
and every weight in \(D_m\) is at least \(m\). The weight of \(x^iv^j\) is \(i+2j\). At weight \(n<m\) abbreviate the coefficients of \(Q=P_x\) by \(q_{nj}=[x^{n-2j}v^j]Q\). Define
\[
 S_w=2^w(2w)!,\qquad D_n^*=S_{n+2}.
\]
The integer table of Theorem 52 contains \(D_n^* q_{nj}\). Here and below a short integer has \(O(\log(2m))\) bits.

**Theorem 57 (exact coefficient construction).** For all \(m\ge7\) the routine table in ladder.py produces the same integers as bridge.py using \(O(m^3)\) additions, multiplications by short integers and exact divisions by short integers, plus \(O(m^2)\) or fewer general operations. The cost is \(O(m^4\log^2(2m))\) bit operations by schoolbook arithmetic, with \(O(m^3\log(2m))\) working bits.

## Constructing the forcing term

**Proof.** Let \(\alpha_i=[z^i]z/\log(1+z)\). Compute the recurrence of Theorem 52 first with common scale \(S_{m+1}\). Each division of \(S_{m+1}\alpha_{i-k}\) by \(k+1\) is exact for \(1\le k\le i\le m+1\), since \((2(i-k))!\) clears the coefficient and the remaining factorial ratio is divisible by \((2k)!\). Change to scales \(S_i\) at the end of this step. Let \(e_{ij}=[x^iv^j]\mathcal E_v\). Differentiating the two elementary functions in Theorem 52 gives
\[
 ((2+x)^2+v)\partial_x\mathcal E_v(x)
                    =-2C(v)+2(2+x)B(v).
\]
For \(i>0\) the coefficient at \(x^{i-1}v^j\) on the left is
\[
     4i e_{ij}+4(i-1)e_{i-1,j}+(i-2)e_{i-2,j}+i e_{i,j-1}.
\]
Missing entries are zero. The only possible appearances of \(e_{0j}\) have zero multiplier. At \(i=1,2\) use \(C_j=(-1)^j\alpha_{2j}\) and \(B_j=(-1)^j\alpha_{2j+1}\). For larger \(i\) the right side is zero. After scaling by \(S_{i+2j}\), the ratios between scales one or two rows apart are short. The resulting division by \(4i\) is exact by the source integrality in Theorem 52.

For \(A=\mathcal E_v/\Delta\), recover its weight \(n\) row by the recurrence \(a_{nj}=2e_{n+2-2j,j}-a_{n,j-1}\) with zero initial predecessor. Only \(0\le j\le\lfloor n/2\rfloor\) is needed. At odd \(n\) the last available source slot, with \(i=1\), gives the extra zero checked by the program. At even \(n\) the unused slot has \(i=0\) and is forced by \(\mathcal E_{-x^2}(x)=0\).

## Removing a summation

Introduce a dummy variable \(Z\) indexing the parameter powers within one weight. For \(n\ge2s+2j\) let
\[
 L_{nsj}=D_n^*q_{n-s,j}\binom{n-s-2j}{s}/((s+1)2^s).
\]
The initial column \(L_{n0j}\) is the desired table entry. For \(s\ge1\), cancellation of adjacent factorials gives
\[
 L_{nsj}=L_{n-1,s-1,j}
     \frac{2(n+2)(2n+3)(n-2s-2j+1)}{s+1}.                       \tag{1}
\]
The entries are integral by \(D_{n-s}^*\mid D_n^*/((s+1)2^s)\). Thus only a short multiplier and divisor are needed. The coefficient row of the shifted part of the divided difference, in the same scale, is
\[
             \sum_{s=1}^{\lfloor n/2\rfloor}(1+Z)^s
                         \sum_j L_{nsj} Z^j .
\]
This follows directly from (4) of Theorem 52. Accumulate in descending order of \(s\), adding the inner row and multiplying the accumulated polynomial by \(1+Z\) each time. Only adjacent entries are added. Subtract the final vector from \(D_n^*a_{nj}\) to obtain the initial column for this weight. In particular no expansion of every separate binomial power is needed.

Formula (1) and the additions cost \(O(n^2)\) short operations at weight \(n\). Only the preceding array and the current one are needed in addition to the table. All integer lengths are \(O(m\log(2m))\) by the coefficient norm of Theorem 52, the factorial scales, and the at most exponential growth of the binomial factors. The intermediate additions cost at most another \(O(m+\log(2m))\) bits. Multiplication or division with a short operand costs \(O(m\log^2(2m))\) by ordinary long arithmetic. Including the scalar and source work proves the claim. \(\square\)

# A certified secant step

Let \(n=\operatorname{bits}(J)\), \(p=\max(1,b+7-n)\), \(u=2^{-p}\), \(m=\lceil(p+12)/2\rceil\), \(N=10m\). Write \(\lambda_*=2\pi/\sqrt{v_*}\). As before, on \(J<32N\) use direct inversion. On the long branch use the unprojected phase map
\(\mathcal F(\lambda)=W((2\pi/\lambda)^2)\) in (5) of Theorem 53 on \(I=[J,J+3]\). In particular \(W\) uses the two shortened chains. We exploit smoothness before any projection or rounding.

**Theorem 58 (certified inverse).** The routine brisk in brisk.py with its default exact table returns rational \(0<l\le v_*\le u'\) with \(u'/l-1\le2^{-b}\). On the long branch it uses at most \(2(2+\operatorname{bits}(p+1))\) evaluations of the map. Its total cost, including the exact table of Theorem 57, is
\[
 O(H^4\log^2(2H))\quad\text{bit operations},\qquad
 O(H^3\log(2H))\quad\text{working bits}.
\]
Space counts a cold call, or the maximum input size across calls when a table is retained. The same bounds hold for compressed input \(R2^{-M}\) with the separate output exponent and input convention of Theorem 51. The choice \(b=(2k+3)n\) guarantees relative width at most \(J^{-2k-3}\) for every integer \(k\ge0\).

## A curvature bound

**Proof.** Theorem 53 gives \(|\mathcal F'|\le1/8\) and \(|\lambda_*-\mathcal F(\lambda_*)|<u/128\). We first prove
\[
                 |\mathcal F''|\le 1/32.                         \tag{2}
\]
Use primes for total derivatives with respect to \(v\) inside this calculation. Each terminal point \(x=a,c\) has \(.9/N\le |x|\le2.5/N,\ |x'|\le N\) by (7) of Theorem 53. Also \(|x''|\le2N^3\). Indeed the starting reverse cost is at most \(125/256\), and each step contributes at most \(N^2\) with the transported term multiplied by a factor at most one. This uses the derivative bounds at all intermediate sites in the proof of Theorem 53.

For clarity, write
\[
 \begin{split}
 L(v)&=\int_0^1(1+vy)^{-1}dy,\quad
 \psi(v)=\int_0^1(1+vy^2)^{-1}dy,\\
 A_0&=\psi+vL^2/(4\psi),\qquad A_1=L/(2\psi),\quad
 T(v,x)=2\int_0^1\frac{x\,dy}{x^2+vy^2}.
 \end{split}
\]
At \(0\le v\le41/J^2<.01\) we have \(\psi>.99\). The first derivatives of \(L,\psi\) have magnitudes at most \(1/2,1/3\), the second at most \(2/3,2/5\). The quotient rule gives \(|A_i''|<10\) for both indices. In detail \(|(1/\psi)'|<1,\ |(1/\psi)''|<1\), so the bounds follow by the product rule. We also use \(|A_0|\le2,\ |A_1|\le1,\ |A'_i|\le2\).

For \(P(x,v)\) we have \(m|x|,m^2v\le1/2\). The absolute norm at \(1/m\) is at most \(172/m\). A derivative of order one in either scaled coordinate costs at most one in the norm bound and one of order two costs at most four, by \(i2^{1-i}\le1,\ i(i-1)2^{2-i}\le4\). Thus \(|P'|\le190N\) and
\[
 |P''|\le 688mN^2+344m^2N+688m^3+344N^3<500N^3 .
\]
For \(T\), the magnitudes of \(T_x,T_v\) are at most \(2/|x|^2,2/(3|x|^3)\). Those of \(T_{xx},T_{xv},T_{vv}\) are at most \(4/|x|^3,2/|x|^4,4/(5|x|^5)\), using \(T_x=-2/(x^2+v)\) and differentiating the integral. Consequently \(|T''|\le50N^5\). The first two derivatives of \(\log(x^2+v)\) cost at most \(8N^2,80N^4\), since the first two derivatives of its argument cost at most \(6,12N^2\).

In abbreviated notation the formula for \(W\) is
\[
 W=A_0(J-2-2N+P(c,v)-P(a,v))+T(v,c)-T(v,a)
          -A_1\log((c^2+v)/(a^2+v)).
\]
The log ratio has magnitude below three. The preceding bounds give \(|W''|\le100J+1000N^5\), while \(|W'|\le J+18N^3\) by Theorem 53. Since \(v=4\pi^2/\lambda^2\), the curvature is bounded by
\[
 (100J+1000N^5)\frac{6400}{J^6}
       +(J+18N^3)\frac{240}{J^4}<1/32
\]
using \(J\ge32N,\ N\ge70\).

## Precision and interval contraction

Use \(D_0=b+2n+8\operatorname{bits}(b+n)+70\) and
\[
 \begin{split}
 E(D)&=2(J+18N^3)+30(D+N+32)N^2+1000(J+N+1),\\
 D&=\max(17,b+12,p+9+\operatorname{bits}(E(D_0))),\qquad \delta=2^{-D}.
 \end{split}
\]
These are the three pre-projection costs in the proof of Theorem 54. That proof gives \(E(D_0)<2^{D_0-p-9}\), hence \(D\le D_0\) and \(E(D)\delta<u/512\). To check that using the shorter precision is legitimate, the series and exponential seed bounds hold for \(D\ge17\). The end boxes follow from \(30(D+N+32)N^2\delta<u/512\), which implies \(4(D+N+32)\delta<.1/N\). Also \(64\delta\le2^{-b}/64\), and \(p\le b\) on this branch. No previous estimate requires any other lower bound on the precision. Thus each raw evaluation, including its final floor, differs from \(\mathcal F\) by less than \(u/512\). No derivative bound on rounded values is assumed.

Start with \(I\), or stop immediately if its inverse interval passes the ratio test of Theorem 51. For a current interval \([l_0,r_0]\) of width \(w>2u\), form the affine interpolant of the two computed endpoint values of \(\mathcal F(\lambda)-\lambda\). It is decreasing with slope magnitude at least
\[
                 7/8-2u/(512w)>3/4 .
\]
At \(\lambda_*\), the magnitude of this line is at most
\(u/128+u/512+w^2/256\). Indeed the ordinary chord interpolation error is at most \(\|\mathcal F''\|_\infty w^2/8\). Equivalently expand at the true point and cancel the first derivatives by the endpoint weights. Floor the zero of the computed line to the grid, giving \(z\). We obtain
\[
       |z-\lambda_*|\le\delta+\tfrac43(u/128+u/512+w^2/256)
                     \le u/16+w^2/128.
\]
The line may have both endpoint values of the same sign. Its zero need not belong to the current interval.

Intersect with the interval about \(z\) of radius \(u/16+\delta\lceil w^2/(128\delta)\rceil\). All endpoints are grid points. The new width satisfies
\[
                    w_{\rm new}\le u/4+w^2/64.
\]
As long as the new width exceeds \(2u\), we must have \(w^2>112u\) and hence \(w_{\rm new}\le w^2/8\). Starting from width three, after \(i\) rounds any still active width is at most \(8\cdot2^{-2^i}\). This proves the stated count. The final width at most \(2u\) permits exactly the ratio calculation of Theorem 51. The proof includes a singleton intersection.

## Cost and compressed targets

A raw evaluation uses \(O(H^2)\) operations on \(O(H)\)-bit integers, counting each square root by binary search as before. Each secant zero is a single exact rational calculation followed by flooring. The \(O(\log(2H))\) rounds fit the budget. Construction and grid scaling of the table fit it by Theorem 57. The direct branch for small \(J\) still costs \(O(H^4)\) by Theorem 51.

For the general input follow the normalization in Theorem 51. In the short case \(J<20\) the exponent \(M\) itself is \(O(H)\). If the terminal index is one, the series used for \(\log 2\) can be summed with no intermediate fraction reductions. For the length \(p'\) of that series use the previous choice of Theorem 30. Starting at zero, process \(j=p'-1,\ldots,0\), replacing the partial value \(z\) by \(2/(2j+1)+z/9\). Divide the result by three. This produces precisely the same rational series and hence the same grid bounds. Numerator and denominator have \(O(H\log(2H))\) bits. Only short multipliers are used before the final division. This gives the same stated bounds for all targets. \(\square\)

# Fast arithmetic by blocks

The short multipliers of Theorem 57 help on ordinary inputs. At very high orders there is a different way to organize the solve. The aim is to process all interactions across a cut at once. In this section \(\widetilde O\) suppresses powers of logarithms. We use the usual softly linear bit bounds for integer products, division, gcd and square roots.

**Theorem 59 (blocked substitution).** The same full table can be constructed in \(\widetilde O(m^3)\) bit operations. With this construction and fast integer arithmetic, Theorem 58 admits an implementation using \(\widetilde O(H^3)\) bit operations, including for compressed input.

## Solving across a cut

**Proof.** Use the common multiplier \(B_*=2^m m! D_{m-1}^*\). At weight \(n\), \(1\le n\le m\), the unknowns are now the coefficients \(p_{ij}\) of \(P\), \(i=n-2j\ge1\). All \(B_*p_{ij}\) are integers divisible by \(2^m\), since \(ip_{ij}=q_{n-1,j}\). The source coefficients at weight \(n+1\) are integral in this scale by Theorem 52. We only need output slots of spatial degree at least two.

Process a half-open interval of weights \([l,r)\). Its incoming data consist of the source at the corresponding output weights \(n+1\) minus the contributions to \(P(F_v,v)-P\) from the already solved weights below \(l\). At a singleton the remaining equation in slot \(x^{i+1}v^j\) is
\[
             2\,\mathrm{data}_{nj}
                  =B_*(i p_{ij}+(i+2)p_{i+2,j-1}).
\]
Use zero for the missing predecessor and proceed in increasing \(j\). The omitted low spatial slots follow by the uniqueness of the divided solution. At a larger interval put \(h=\lceil(r-l)/2\rceil,\ c=l+h\). Solve the left half first. Subtract its contributions from the right data, then solve the right half. In this cross contribution only \(P(F_v,v)\) enters, since the unshifted terms have too low a weight. The singleton uses exactly the leading increment and each off-diagonal pair belongs to one split. This proves the recursion by induction.

## Cost of a group of terms

Group the left terms by \(b\le j<b+h\), with \(b=0,h,2h,\ldots\). Put \(a=\max(0,l-2(b+h-1))\). Each nonempty group can be written \(x^av^b T(x,v)\), where \(\deg_x T\le3h,\ \deg_v T<h\). This follows by subtracting the lower bounds on the exponents from \(i+2j<c\). The term to evaluate is
\[
          v^b F_v(x)^a\, T\big((1+x)^2/2+(v-1)/2,v\big).            \tag{3}
\]
Only a weight increase of at most \(2h\) matters, since the largest output weight is \(r\). In \(F_v^a\) retain only the terms
\[
 \sum_{s=0}^{t}\binom as x^{a-s}(x^2+v)^s 2^{-s},\qquad t=\min(a,2h).
\]
After removing \(x^{a-t}\), both degrees are \(O(h)\). All coefficients here can be formed by adjacent binomial ratios in \(O(h^2)\) arithmetic operations. Higher terms cannot contribute since substitution never decreases weight.

For the small polynomial of \(x\)-degree \(d\), use a shift by \((v-1)/2\), then substitution of \(x^2/2\), then a shift by one. For a shift by \(a_0\) and \(T=\sum t_i(v)x^i\) the output at \(k\) equals
\[
 \frac1{k!}\sum_{i\ge k}i!t_i(v)\frac{a_0^{i-k}}{(i-k)!}.
\]
Reverse the first list and convolve with the second. The first kernel can be scaled by \(2^d d!\) and the second, of degree at most \(2d\), by its factorial. Divide out the factorials exactly, keeping the powers of two. This evaluates (3) using a fixed number of bivariate products in degrees \(O(h)\). The resulting scale besides \(B_*\) is \(2^{2d+t}\), removed at the end. This last division on retained slots is exact because the original coefficients contain the factor \(2^m\) and each original monomial of \(P\) has \(x\)-degree at most \(m\).

All intermediate integers have \(O(m\log(2m))\) bits by Theorem 52 and the bounds on factorials, binomial coefficients and the common multiplier. For a product encode \(x\) as \(X\) and \(v\) as \(X^L\), with \(L\) larger than the sum of the two spatial degrees. The resulting univariate length is \(O(h^2)\). Packing with \(O(m\log(2m))\) bits per coefficient, including carry space for the sum of products, costs \(\widetilde O(h^2m)\) bit operations with fast multiplication. Signed entries can be split into positive and negative parts. The reference program blocked.py uses integer polynomial multiplication after this first encoding. The asymptotic bound allows explicit packing independently of a library's choice of multiplication routine.

There are \(O(1+m/h)\) groups per interval and \(O(m/h)\) intervals of comparable size on a level. Their total cost is \(\widetilde O(m^3)\) per level, with logarithmically many levels. The scalar and forcing work has just \(O(m^2)\) general operations on the same bit lengths. Conversion back to the requested row scales is exact. For inversion, each evaluation now uses \(O(H^2)\) operations including \(O(H)\) roots, each operation of cost \(\widetilde O(H)\). There are logarithmically many evaluations. Direct bisection with short horizon and the separate-exponent branch in Theorem 58 also fit this budget. \(\square\)

The factorial convolution is the familiar fast Taylor shift of J. von zur Gathen and J. Gerhard, \emph{Fast algorithms for Taylor shifts and certain difference equations} (1997). Processing known coefficients while further coefficients are still being solved is related to J. van der Hoeven, \emph{Faster relaxed multiplication}. For general univariate composition see Y. Kinoshita and B. Li, \emph{Power Series Composition in Near-Linear Time}, arXiv:2404.05177. The specific ingredients in the present solve are the weight cut, the short ranges remaining after extraction of two monomial factors, and the common integer scale for the triangular substitution.

## Measurements and limitations

The following cold medians (milliseconds, three trials) were measured with CPython 3.12.14 on one AMD64 machine. The optional script briskbench.py checks equality of the tables before accepting the comparison.

| Order | Original table | Theorem 57 | Block reference |
|---|---|---|---|
| 32 | 2.49 | 1.50 | 25.26 |
| 64 | 32.01 | 5.94 | 253.47 |
| 96 | 154.32 | 21.64 | 1224.62 |
| 128 | 517.27 | 59.29 | 3145.43 |
| 160 | 1496.53 | 137.07 | --- |
| 208 | 5750.76 | 388.85 | --- |

The block reference pays for many conversions and much larger intermediate polynomials. We observed no crossover in its tested range and omitted its last two timings. The default solver uses Theorem 57. Here are end-to-end medians with \(t=4/3\) and the same requested accuracy. Each pair of intervals intersects.

| \(J\) | Bits | Theorem 51 | Theorem 58 | Old evaluations | New evaluations |
|---|---|---|---|---|---|
| 10000 | 48 | 8.75 | 3.43 | 12 | 8 |
| 1000000 | 72 | 7.70 | 4.36 | 3 | 8 |
| 24000 | 128 | 80.92 | 16.83 | 31 | 10 |
| 50000 | 240 | 594.34 | 83.55 | 47 | 12 |
| 80000 | 400 | 6259.80 | 463.02 | 99 | 14 |

At \(J=80000\) the returned relative widths were approximately \(1.98\cdot10^{-122}\) and \(1.24\cdot10^{-123}\). At \(J=10^6\) the older iteration needs fewer evaluations because its contraction is very strong. The shorter precision and new table still help there. These are local timings with other workloads present. They do not establish uniform speed ratios.

# Sharp bounds for the number of zeros

Put \(g(\alpha)=(\Phi(2^\alpha)+\alpha,\Xi(2^\alpha),\Xi_2(2^\alpha),\Xi_3(2^\alpha))\) as in Theorem 55. For \(1\le d\le4\) let \(n=\binom{4+d}{4}\), \(K=\lfloor n/2\rfloor\), \(D=2K+1\).

**Theorem 60 (sharp zero count).** For every nonzero complex polynomial \(Q\) of total degree at most \(d\), the periodic analytic function \(f=Q(g)\) has at most \(2K\) zeros per period, counted with multiplicities, even in the closed strip \(2\pi|\Im\alpha|\le\log(11/10)\). The bounds at \(d=1,2,3,4\) are respectively \(4,14,34,70\). For each of the four degrees a real polynomial of that degree attains the bound with all zeros real and simple.

## Reducing high frequencies in the presence of too many zeros

**Proof.** Write \(z=\exp(2\pi i\alpha)\), \(f=\sum_{k\in\mathbb Z}c_k z^k\) and \(R=11/10\). By Theorem 55 the series converges in a larger open annulus. Suppose there are \(D\) zeros in \(R^{-1}\le |z|\le R\), repetitions allowed up to multiplicity. Form the monic polynomial \(B(z)\) with exactly these roots. Set
\[
 W_j=\binom{D}{K+1-j}\quad(0\le j\le K),\qquad
 V_s=\binom{2D+s-2}{s-1}\quad(s\ge1).
\]
We claim that the unique Laurent polynomial supported in \([-K,K]\) agreeing with \(z^{K+s}\) at these roots to their selected multiplicities has coefficient at frequency \(k\) bounded by \(W_{|k|} V_s R^{2K+s}\).

Indeed, multiply by \(z^K\), divide \(z^{D+s-1}\) by \(B\), then divide the remainder by \(z^K\). This gives existence and uniqueness because the roots are nonzero and a polynomial of degree below \(D\) divisible by \(B\) vanishes. The quotient in the division is
\[
 \sum_{h=0}^{s-1}p_h z^{s-1-h},\qquad
 \sum_{h\ge0}p_h u^h=\prod_{\beta:B(\beta)=0}(1-\beta u)^{-1}
\]
with repetitions. Hence \(|p_h|\le\binom{D+h-1}{h}R^h\). In the product of quotient and divisor, the coefficient at \(b=K+k\) has absolute value bounded by
\[
 R^{D+s-1-b}
 \sum_{r=0}^{s-1}\binom{D}{b-r}\binom{D+s-2-r}{s-1-r}.
\]
A binomial with out-of-range lower index is zero. Use
\(\binom D{b-r}\le\binom Db\binom Dr\), since
\(\binom Db\binom br=\binom D{b-r}\binom{D-b+r}r\).
Bound \(\binom Dr\) by \(\binom{D+r-1}r\) and convolve the two series for \((1-u)^{-D}\). The resulting bound is \(\binom Db V_s R^{2K+s}\). Negative frequencies follow by replacing \(z\) and the roots by their reciprocals. The larger of \(\binom D{K+k}\) and \(\binom D{K-k}\) is \(W_{|k|}\).

The interpolant of \(f\) is zero. Termwise interpolation is valid since values and finitely many derivatives converge absolutely and interpolation for fixed nodes is a finite linear map of these data. Equivalently the bounds just obtained are summable against the geometric Fourier decay. It follows that
\[
 U:=\max_{|k|\le K}\frac{|c_k|}{W_{|k|}}
 \le\sum_{s\ge1}V_s R^{2K+s}(|c_{K+s}|+|c_{-K-s}|).
\]

## Controlling the higher Fourier coefficients

Let \(A\) be the \(n\)-by-\(n\) continuous moment matrix of Theorem 55, and \(q\) the vector of polynomial coefficients. Use the same ordered monomials as there. Write \(y=Aq\), indexing entries from zero, and \(w_i=W_{\lfloor(i+1)/2\rfloor}\). Then \(|y_i|\le w_i U\). Indeed \(y_0=c_0\) and the moments at \(j\ge1\) are
\[
 a_j=(c_j+c_{-j})/2,\qquad b_j=(c_{-j}-c_j)/(2i)
\]
for the cosine and sine, respectively, where \(i\) in the denominator is the imaginary unit. There is no extra factor of two in these moments. For \(d=4\) the last prescribed moment is \(a_{35}\), while \(U\) still uses both signed frequencies at 35. Invertibility of \(A\) implies \(U>0\).

For \(j>K\) write \(A_j^c,A_j^s\) for the cosine and sine rows of the same monomials, and let \(Z_j^c=A_j^c A^{-1}, Z_j^s=A_j^s A^{-1}\). Thus
\[
 |c_j|+|c_{-j}|\le 2(|a_j|+|b_j|)\le
 2U\sum_{i=0}^{n-1} w_i\big(|(Z_j^c)_i|+|(Z_j^s)_i|\big).
\]
The script sharpzeros.py verifies the following bounds with \(R=11/10\).
\[
 \begin{split}
 L_d&=2\sum_{j=K+1}^{385} V_{j-K} R^{K+j}
    \sum_{i=0}^{n-1} w_i\big(|(Z_j^c)_i|+|(Z_j^s)_i|\big),\\
 B_d&=\sum_{h,i=0}^{n-1} |(A^{-1})_{hi}|w_i <10^{234}.
 \end{split}
\]
| Degree \(d\) | Dimension \(n\) | \(K\) | Upper bound for \(L_d\) |
|---|---|---|---|
| 1 | 5 | 2 | .000102 |
| 2 | 15 | 7 | .000651 |
| 3 | 35 | 17 | .041 |
| 4 | 70 | 35 | .36 |

For \(j\ge386\), each signed Fourier coefficient is bounded by \(10^{112}22^{-j}\|q\|_1\), with \(\|q\|_1\le B_d U\). The ratio of successive upper bounds including the interpolation factor is
\[
 \frac R{22}\frac{2D+j-K-1}{j-K}<\frac12 .
\]
Hence the omitted sum divided by \(U\) is at most
\[
 4\cdot10^{346} V_{386-K} R^{K+386}22^{-386}<10^{-26}.
\]
We obtain \(U\le (L_d+10^{-26})U<U\), a contradiction.

## Sharpness and interpolation

Choose the real polynomial with \(y\) the unit vector at the cosine of frequency \(K\). Its lower frequencies all vanish. If it has fewer than \(2K\) sign changes, write the sign changes in one period as \(\alpha_1,\ldots,\alpha_{2h}\), with \(h<K\). The count is even by periodicity. Then
\[
 \prod_{r=1}^{2h}\sin(\pi(\alpha-\alpha_r))
\]
is a real trigonometric polynomial of degree at most \(h\) whose product with \(f\) has a constant weak sign and a nonzero integral, including the case of the empty product. This contradicts orthogonality. There are therefore \(2K\) distinct sign changes, all simple by the upper bound. No other zeros occur in the strip. The polynomial has degree exactly \(d\) by the smaller bounds at lower degree and the absence of zeros for nonzero constants. This also gives a second proof for the specific 70-zero example of Theorem 55. \(\square\)

**Corollary (Hermite interpolation).** For \(d=1,2,3\), prescribing values and successive derivatives at any nodes in the strip, distinct modulo one, gives a unique polynomial in the four profiles whenever the total number of conditions is \(n\). At each node the list starts with the value and continues through consecutive derivatives. For \(d=4\), any 71 such conditions determine a polynomial uniquely if consistent. Some sets of 70 distinct real sites fail to do so.

**Proof.** The difference of two solutions would have too many zeros counted with multiplicities. For \(d=1,2,3\) the map is square and injective, hence onto. At \(d=4\) the zeros of the extremal witness show failure of injectivity for one 70-point set. \(\square\)

## Reproducing the finite bounds

The new calculation reuses the validated real phase evaluator of Theorem 55 with weight 172 and 12288 sites on each side. Its two-tail allowance is below \(2\cdot10^{-314}\), checked again at these parameters with exact rationals. Use 1792-bit ball arithmetic throughout. Sample at \(\alpha_\ell=(2\ell+1)/(2\cdot770)\) for \(0\le\ell<770\). Multiply the sample matrix by the discrete cosine and sine rows with weights \(1/770\). Enlarge every entry at frequency \(j\), including zero and both tests at \(j=385\), by
\[
                  4\cdot10^{112}22^{-(770-j)} .
\]
The shift modifies the folded terms by factors of modulus one. At 385 the two opposite frequencies coincide modulo 770, so the folded term there must be included. All enlargements precede the linear solves.

For each degree check the determinant interval of Theorem 55 anew. Solve \(A^{\mathsf T} z^{\mathsf T}=(A_j^c)^{\mathsf T}\) and the sine counterpart together by interval LU factorization. This directly encloses the required rows without first enclosing the inverse and then multiplying its entries by the moments. Solve \(AX=I\) separately for \(B_d\). Use the exact integer weights \(W,V\) before absolute summation. For \(d=4\) the last column independently gives a witness coefficient norm below \(2\cdot10^{232}\) and the weighted sum of the absolute higher cosine and sine moments through 385 below .000105. The remaining derivative sum, in units of \(2\pi\) for \(f/2\), is at most \(8\cdot386\cdot10^{344}22^{-386}<10^{-169}\). The proof of the sharp upper bound uses the whole matrix and is independent of this last-column diagnostic.

# Completing a list of zeros

For the same four profiles, the exceptional 70-point sets have an additional structure. Write \(A\) for the moment matrix at degree four, and \(\gamma\) for the last entry in \(A_{35}^s A^{-1}\). Set \(\theta=\arctan(\gamma)/\pi\). The interval calculation below gives
\[
             .49455667943618457861<\gamma<.49455667943618457862.
\]

**Theorem 61 (completion of the zeros).** Any 69 real phases modulo one, with repetitions specifying multiplicity, determine a unique real quartic up to scaling whose restriction to the profile curve vanishes there. Its zeros are completed by one further real phase, possibly already on the list. With all 70 phases counted with multiplicity,
\[
          \left\|\sum_{r=1}^{70}\alpha_r-\theta\right\|_{\mathbb R/\mathbb Z}
                   <.00035 ,
\]
where the norm denotes distance to the nearest integer. In particular, fix any 68 real phases, with sum \(S\). The operation that pairs a 69th phase \(x\) with the last phase is a real analytic orientation-reversing involution of the circle. It has exactly two fixed points and stays within .00035 of the reflection \(x\mapsto\theta-S-x\) in period units.

## The two extreme coefficients

**Proof.** A nonzero real solution of the 69 homogeneous conditions exists by dimension. The number of real zeros counted with multiplicity is even, since a sign change occurs precisely at an odd-order zero. Theorem 60 therefore gives exactly 70 zeros. Their number also forces degree four.

Take any such solution. Write \(z_r=\exp(2\pi i\alpha_r)\), \(B(z)=\prod_r(z-z_r)\), and \(p=B(0)=\prod_r z_r\). Reset the weights and norm to
\[
 W_j=\binom{70}{35-j},\quad w_i=W_{\lfloor(i+1)/2\rfloor},\qquad
 U=\max_{|k|\le35}|c_k|/W_{|k|}>0.
\]
To reduce \(z^{j+35}\) for \(j\ge36\) modulo \(B\), repeat the division of Theorem 60 with divisor degree 70 and quotient degree \(j-35\). The coefficient at \(b\in[0,70]\) in the remainder is bounded by
\(\binom{70}b\binom{139+j-35}{j-35}\).
For \(z^{35-j}\), first do this division with the reciprocal roots, then replace the variable by \(1/z\) and multiply by \(z^{70}\). This gives a polynomial of degree at most 70 that agrees to the selected multiplicities, with the same coefficient bounds by binomial symmetry.

Replace all the high terms of \(z^{35} f\) by these representatives, keeping the central polynomial unchanged. The result has degree at most 70 and vanishes with the prescribed multiplicities. Thus for some \(C\),
\[
        c_k+e_k=C[z^{35+k}]B,\qquad
        |e_k|\le .000817\,W_{|k|}U,\qquad |k|\le35.
\]
Here \(e_k\) collects the high terms. To verify the inequality, the transposed interval solves in sharpzeros.py give
\[
 2\sum_{j=36}^{385}\binom{139+j-35}{j-35}
      \sum_{i=0}^{69} w_i\big(|(Z_j^c)_i|+|(Z_j^s)_i|\big)
        <.000816 .
\]
The new weights are no larger than in Theorem 60, so the weighted inverse still costs less than \(10^{234}\). The missing tail costs at most \(4\cdot10^{346}\binom{139+351}{351}22^{-386}<10^{-26}\) by the same geometric comparison. Separately, for \(Z_{35}^s=A_{35}^s A^{-1}\) the calculation gives
\[
 \sum_{i=0}^{68} w_i |(Z_{35}^s)_i|<.00024,\qquad
             |b_{35}-\gamma a_{35}|\le .00024 U .
\]
These tests include the shifted-grid allowances before solving, just as for Theorem 60.

Since \(|[z^{35+k}]B|\le W_{|k|}\), one has \(|C|\ge(1-.000817)U\). The leading term gives \(|c_{35}|\ge(1-2\cdot.000817)U\). If \(a_{35}=0\), the sine bound contradicts this. Consequently the cosine moment does not vanish on any nonzero real solution of the 69 conditions, proving uniqueness up to scaling.

Let \(\omega=(1+i\gamma)/(1-i\gamma)=\exp(2\pi i\theta)\). The sine bound gives
\[
 |c_{-35}-\omega c_{35}|=
 \frac{2|b_{35}-\gamma a_{35}|}{|1-i\gamma|}\le 2\cdot.00024 U.
\]
Using the constant and leading terms,
\[
        |p-\omega|\le \frac{2(.000817+.00024)}{1-.000817}
                  <.00212< 2\sin(.00035\pi).
\]
This proves the stated bound on the phase sum.

## Dependence on one prescribed phase

The 69 conditions are independent by uniqueness. The first 68 therefore leave a real plane of polynomials. Divide their restrictions by the fixed product of 68 sine factors as in the sharpness proof, with repetitions. The quotients are real analytic and periodic, including at the removed zeros. For a basis \(u,v\) of this plane of quotients the pair \(u(x),v(x)\) cannot vanish simultaneously, by independence of the added condition even at a repeated point. At a node already imposed with multiplicity \(m\), the quotient value is a nonzero constant times the original derivative of order \(m\). Thus
\[
             F(x,y)=u(x)v(y)-v(x)u(y)
\]
has precisely two real zeros in \(y\) per period counted with multiplicity, one at \(x\). Dividing by \(\sin(\pi(y-x))\) removes that one zero locally and leaves the partner as a simple zero, also when the two coincide. Indeed at coincidence the numerator has order exactly two in \(y\), while the denominator has order one. The division is jointly analytic there because \(F(x,x)=0\) identically. The implicit function theorem gives real analytic dependence in local circle coordinates. Uniqueness under exchanging the two added phases gives the involution property. By the uniform distance bound the partner map is homotopic to the indicated reflection, so has degree \(-1\). It is a homeomorphism because it is a continuous involution. Hence a lift is strictly decreasing and its difference from the identity decreases by two in each period, meeting exactly two integers on a half-open period. \(\square\)

## A strict departure from reflection

**Corollary.** With 68 copies of phase zero fixed, the partner map \(P\) of Theorem 61 satisfies
\[
 .1461899<P(0)<.1461900,\qquad .6461901<P(1/2)<.6461902 .
\]
Thus \(P\) differs from every reflection \(x\mapsto c-x\) modulo one.

**Proof.** Normalize the polynomial by \(a_{35}=1\), permitted by Theorem 61. Form a matrix \(F\) with 68 rows of derivatives at zero of orders 0 through 67. Append the derivative of order 68 at zero in the first test and the value at \(1/2\) in the second. The last row is the cosine moment at 35. For each test let \(B\) contain the two evaluation rows at the claimed bracket endpoints. Solve \(F^{\mathsf T}Y=B^{\mathsf T}\) by interval LU. The last row of \(Y\) encloses the two values for the normalized polynomial.

The script sharpzeros.py uses exactly the moment enclosures of Theorem 60. Divide the derivative of order \(j\) by \((-1)^{\lfloor j/2\rfloor}(2\pi\cdot35)^j\), which preserves its vanishing. For \(1\le k\le385\) the resulting multiplier at zero is \(2(k/35)^j\) on the cosine moment for even \(j\), on the sine moment for odd \(j\). At \(1/2\) insert the factor \((-1)^k\). Include the mean for evaluations. Each entry for a derivative or value has additional tail allowance
\[
          8\cdot10^{112}(386/35)^{68}22^{-386},
\]
since successive majorants have ratio at most \((387/386)^{68}/22<1/2\). The enclosed signs are positive then negative in the first test, negative then positive in the second. Neither interval contains a prescribed zero. By uniqueness each brackets the partner. A reflection would require \(P(1/2)=P(0)+1/2\) modulo one, which the disjoint intervals exclude. \(\square\)

## Comparison with trigonometric interpolation

If the only restriction on an ordinary real trigonometric polynomial through harmonic 35 is \(b_{35}=\gamma a_{35}\), the corresponding sum of the 70 root phases is exactly \(\theta\) modulo one. This follows by comparing the leading and constant coefficients after multiplying by \(z^{35}\). See also A. P. Austin, \emph{On trigonometric interpolation in an even number of points}, Electronic Transactions on Numerical Analysis 58 (2023), 271--288, Theorem 4.1. Here the low and high harmonics interact. The estimates above bound the resulting displacement for every multiset, including arbitrarily close and coincident phases. The lower bound from orthogonality in Theorem 60 is the classical Sturm--Hurwitz argument. For Chebyshev systems and zero counts on curves see O. R. Musin, \emph{Chebyshev systems and zeros of a function on a convex curve}, arXiv:0903.1908.

