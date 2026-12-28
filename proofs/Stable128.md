# A stable lower bound from angular data

[Theorem 288](../paper/Rate128.tex) · [Angular normalization](RelativeAngle128.md) · [Exact rational checks](../computations/stable128.py) · [Output](../computations/stable128.log)

## Purpose and inputs

For the physical application start with the interleaved normalized trace in Section 776. Its real coefficients are \(a_i\) with \(v_i=1+a_i\), and \(\lambda=\inf v_i\). Use normalized Lebesgue measure for angular square norms. The trace can omit any certified prefix, including all terms through \(m=259\) on the stronger evidence of [Theorem 272](Mixed128.md). Then reindex the remaining entries from 1. Removing the prefix is optional. If a polynomial is applied without removing it, its cost must be counted.

The estimate here uses only a certified bound \(A\) on the square norm of the trace and an evaluation of **one** transformed square norm. A large positive error in one coefficient can make a high-degree trial polynomial with prescribed roots very sensitive. Here the map from the full trace to the transformed trace is nonexpansive in the square norm. The construction also gives a finite sufficient degree from a proposed gap, without knowing large-order asymptotic constants.

## Constructing the polynomial

Choose \(t<1\), \(B\ge A+1-t\) and odd \(m\ge3\). On the full window \([t-B,t+B]\) use the polynomial
\[
 G(x)=B\int_{d}^1(y-d)w(y)\,dy,\qquad d=(x-t)/B,
 \qquad
 w(y)=\frac{K(y)}{\int_{-1}^1 K},
 \quad K(y)=\left(\frac{\sin(m\arcsin y)}{my}\right)^4 .
\]
Take the removable value at zero. Expansion of \((\sqrt{1-y^2}+iy)^m\) uses only even powers of the radical in its imaginary part. Thus \(w\) is polynomial of degree at most \(4m-4\). If \(w(y)=\sum w_jy^j\), the polynomial for \(G/B\) in \(d\) is
\[
 \sum_j\frac{w_j}{j+2}-\frac d2+\sum_j\frac{w_jd^{j+2}}{(j+1)(j+2)}.
\]
This is the expression used in the rational checks. Set \(\eta=G(1)\), \(\xi=G(t)\), \(H=G-\eta\). Since \(H(1)=0\), the quotient \(Q(x)=H(x)/(x-1)\) is polynomial. With \(M_j=\sum a_i^2v_i^j\),
\[
 \|H(v)\|_2^2=\sum_{j=0}^{8m-6}[x^j]Q^2\,M_j .
\]
Equivalently replace each nonconstant power of \(a\) in \(H(1+a)\) by a circular convolution power of the trace. Normalize the circle to have mass one. These operations are legitimate by square summability and Parseval. There is no constant sequence to sum. Using \(G\) itself in the infinite norm can give a divergent answer.

## The error and the degree

On the window, \(G'=-\int_d^1w\) and \(G''=w(d)/B\). Symmetry gives \(G(x)\ge(t-x)_+\). It follows that \(L=t-\eta-\|H(v)\|_2\le\lambda\). Indeed each \(v_i\) is at least \(t-\eta-|H(v_i)|\). The window covers both 1 and all possible \(v_i\). The error transfer holds for any two inputs in that window by the derivative bound, then the square norm and reverse triangle inequality.

The upper bound on the cost when \(\lambda\ge t\) uses the centered value \(\xi\). Secants of a convex decreasing function between \(x\) and 1, for any \(x\ge t\), have absolute slope no larger than \((\xi-\eta)/(1-t)\). This includes points \(x>1\). Thus
\[
 \lambda\ge t\quad\Longrightarrow\quad
 L\ge t-\eta-A\frac{\xi-\eta}{1-t}
 \ \ge\ t-\frac{9B}{14m}\left(1+\frac{A}{1-t}\right).
\]
The second inequality uses \(0\le\eta\le\xi\). For the mass estimate, on \(0\le y\le1/m\) we have \(my\le m\arcsin y\le\pi/2\), hence \(\sin(m\arcsin y)\ge my(1-m^2y^2/6)\). Integrating the fourth power after division gives at least \(14/(9m)\) on the symmetric interval. Bounding \(K\) by one up to \(1/m\) and \((my)^{-4}\) thereafter gives \(\int_0^1 yK<1/m^2\). These estimates give the assertion for \(\xi\).

For a uniform one-sided error choose \(B=1+2A\), maximize \(L\) over \(t\in[\min(1-A,1/2),1/2]\) and cap the answer at \(1/2\). This is a compact interval containing \(\min(\lambda,1/2)\) since \(|a_i|\le A\). The objective is continuous by the polynomial formula, including when its norm vanishes. The difference below the true capped margin is at most \(9(1+2A)^2/(14m)\). A grid of mesh \(h\) suffices with additive loss at most \(h\) by rounding the comparison value down to a grid point including the left endpoint. For a pure sign test even one choice of \(t\) suffices if the resulting lower bound is positive.

For the sharpness assertion the comparison class consists of **all polynomial majorants of the positive part on the window with absolute slope at most one**. It is not a lower bound on every procedure using moments. The polynomial in Section 787 has corner excess \(\xi\). Conversely apply the circle derivative estimate to \(P'\) as in that section. If \(P'(t)\ge-1/2\), the derivative on the left interval of length \(B/(56D)\) is at least \(-3/4\), while \(P\) must majorize the line of slope \(-1\) there. Otherwise on the right interval the derivative is at most \(-1/4\), while \(P\) must remain nonnegative. Both imply the stated excess. This optimality statement is uniform on a nondegenerate window.

## Examples and remaining data

With \(A=4\), \(t=1/2\), \(B=9/2\), the exact checks use the slightly weaker \(L\ge1/2-\eta-8\xi\) whenever \(\lambda\ge1/2\). Already \(m=29\) gives a lower bound above .08884 in that case. At \(m=55\) the lower bound exceeds .28333. These are guarantees on a class of inputs. Neither bound on the physical input has been verified. The script checks the moment identity and inequalities on 1,575 rational cases at smaller degrees, including negative, repeated and zero entries. Take all entries after the four test coordinates to be 1.

If a certified trace approximation has normalized square-norm error \(\sigma\), allow both inputs in the window. Subtract \(\sigma\) from an approximate lower bound, including if \(m,t\) were selected from approximate data. Separately account for any error incurred evaluating the norm. No empirical condition number of the Hankel matrix is assumed. Expanding into monomials can be severely ill-conditioned even with this nonexpansive input map. Exact rational evaluation or a rigorous enclosure is necessary. The formula does not supply the missing physical trace. An isolated negative coefficient, invisible to a fixed measured prefix, still invalidates onset.
