# Replacing a long prefix by two endpoint calculations

This addendum extends the example in Notes/FastPrecision.md of article 146. Use the notation of Notes/Parity.md and Notes/Window.md. The result below works for an arbitrary **positive finite exponential mixture** satisfying a local test. There is no upper bound on the largest rate. There can be other active sites on either side of the strip. The result concerns the incoming moment. The usual screening, suffix and threshold tests are still needed.

## A local accuracy theorem

Let \(h=u+2r\), \(u\ge0\) even, \(r\ge1\), \(b=h+1\). Write \(X_j=B_j+1/2+d_j=\gamma_j+d_j\) for the true plateau data and \(q_j=m_{j+1}/m_j\). Suppose
\[
 0<R\le P\le Q\le10^{-6},\qquad
 R\le q_{\max(0,u-2)},\quad q_{h-2}\le P,\quad q_h\le Q .
\]
For \(L\ge\log(1/R)\) put \(A=(68P)^{1/3}+\sqrt{17P}\). Check
\[
                 96LA+120LQ\sqrt{32/R}\le 1/64 .                 \tag{1}
\]
With the terminal height fixed to \(v\), minimize
\[
 \int_{u+1}^b |K_y|+(2q_u-1/2)y_{u+1}
\]
over all \(2r\) free heights, without constraints. Let \(G(v)=B_h(y)+1/2\). Then \(G\) is well defined and nondecreasing on the whole real line, and
\[
 \boxed{\quad |X_h-G(x_b)|\le E:=14q_u\,64^{-r} .\quad}           \tag{2}
\]
In particular, to get error at most \(\varepsilon\) it suffices to have \(r\ge\log_{64}(14P/\varepsilon)\) pairs that pass the test. The two outer moment queries and one inner query are at explicit absolute indices. This counts the retained dimension, without asserting that such a stretch always exists or that the finite solve is cheap at a given bit precision.

### Proof

For any fixed terminal, coercivity follows from the telescoping linear-interpolant estimate of FastPrecision.md since \(0<2q_u<1/2\). Two minimizers have a minimizing midpoint. The two kernels cannot have opposite strict signs on an interval and neither can vanish identically on a cell. Their signs therefore agree almost everywhere, giving the same outgoing moment. Gradient monotonicity for the whole finite functional, with all interior derivatives zero at both minima, gives \((G(v)-G(v'))(v-v')\ge0\).

Here are the reductions needed to apply the pair proof in that note uniformly.

1. **Rate bound on the relevant interval.** If \(u\ge2\), monotonicity of the one-cell density ratio gives \(p(u)/p(u-1)\ge q_{u-2}\ge R\). Hence \(\log p\) has every secant slope at least \(-L\) to the right of \(u\), and \(p(u-a)\le e^{La}p(u)\) for \(0\le a\le1\) by the chord on the preceding cell. If \(u=0\), \(p(2)/p(1)\ge q_0\) suffices since the first retained cell starts at 1. Thus at every retained cell start \(j\), \(m_j>p(j)/(4L^2)\) and \(\int_j^{j+1}p\le5Lm_j\). Only the local secant bounds and monotonicity are needed for the root comparisons.
2. **No hidden interior multipliers.** Parity gives \(d_j=0\) on odd sites. For even \(u+2\le i\le h\), the ratio \(T_i\) of Window.md is at most \(1/R\), also when \(i=2\). By (1), \(Q/\sqrt R\le1/(7680L\sqrt{32})\), so \(T_i(5q_i)^4\le625Q^4/R<1.75\). The arc exclusion gives \(d_i=0\). We do not need \(d_u=0\).
3. **True inputs.** At every even \(j=u,\ldots,h\), Parity.md gives \(X_j\le16q_j\). Balance gives \(t_{j+1}>.68\) since \(.312^2+16Q+.000685<.32^2\). Thus \(x_{j+1}\ge .68^2m_{j+1}\). If \(x_j<0\) then \(j\ge2\), and balance, with zero odd depths, gives \(a=1-t_{j-1}\le1-t_{j-1}^2=e_j^2-2d_j\le(16q_j)^2\). The negative height lemma in Two.md gives
\[
    -x_j\le a p(j-a)\le 8aL^2m_j<.01m_j .
\]
Indeed \(La\le256LQ^2<.01\) and \(2048(LQ)^2<.01\) by (1). For \(j=0\) use \(x_0=0\). The entering-root upper bound \(x_{j+1}\le 1.01e_jm_j/(1-e_j)\) and \(e_j\le.312\) now give \(X_j\ge e_j>q_j/4\).
4. **Single pair.** For a pair ending on even cell \(i\), use incoming \(\theta\in[q_{i-2}/32,17q_{i-2}]\) and terminal \(0<y\le2m_{i+1}\). In the proof of FastPrecision.md one now has \(R/32\le\theta\le17P\). In particular \(5L\sqrt{17P}/(1-\sqrt{17P})<.003\), \((5Q)^4<R/32\), and \(.312\cdot.688^2>.003\cdot.312+2Q\). The two-cell positivity proof applies. With \(a=1-t_{i-1}\), \(c=e_{i-1}\), its root estimates give \(a\le A\), \(La<.01\) and \(t_i\le16Lac\). The derivative argument there uses the bounds \(p(i)\le p(i-v)\le2p(i)\) for \(0\le v\le a\), \((1-5Q)^2-5L\sqrt{17P}>.9\), and \(25/(.9(1-\sqrt{17P})^2)<40\). These all follow from (1). Consequently the outgoing derivative at this fixed terminal satisfies
\[
 0\le W_\theta\le96La+120LQ/\sqrt\theta\le1/64 .
\]
There is no derivative estimate required with respect to a variable terminal.
5. **Concatenation.** At the true terminal \(v=x_b\) the true restriction solves the same unconstrained strip problem with linear coefficient \(X_u-1/2\), by the contact equations and step 2. For each pair compare both solutions first at the common true pair terminal. The two terminal changes for the artificial prefix and for the common remaining suffix have opposing signs in the gradient monotonicity inequalities of FastPrecision.md. This bounds the actual outgoing difference by the fixed-terminal difference. At the last pair the two terminals are already identical. Uniqueness at the true terminal covers equalities. The initial discrepancy is at most \(14q_u\). After a pair the new discrepancy is at most \(14q_{i-2}/64\le14q_i/64\), keeping the artificial incoming value in \([q_i/32,17q_i]\) because \(1/4-14/64=1/32\). Induction proves (2).

## Two endpoint evaluations are enough

In the four-corner calculation on the free-left suffix let the first height have trial bounds \(\ell<H\). At the low face use an **upper** bound for \(G(\ell)+E-1/2\). At the high face use a **lower** bound for \(G(H)-E-1/2\). No assumption that the true first height lies in the box is needed.

To prove this, write \(\delta=X_h-G(x_b)\). Through the values of \(G\) at \(\ell,H,x_b\) in increasing argument order, interpolate by a nondecreasing continuous piecewise linear function, extending constantly outside. Coincident arguments have identical values. Add \(\delta-1/2\) to that function and integrate once. The resulting convex boundary potential has the correct derivative at the true height and satisfies both trial face inequalities. Its derivative depends only on the first free height. The reduced gradient, rectangular zero, supporting inequality and backwards uniqueness proofs in Window.md therefore apply verbatim. This argument uses one common unknown offset. Independently chosen endpoint errors need not themselves define a monotone interpolant.

## Verified example and scope

Run `python -B Local.py` here with the matching article folder alongside this review. The checker reads the pole lists from the article and the suffix trial from [Probes.json](Probes.json). The solver proposes two alternating corners separately for each of the two prefix minimizations. The sign checks on the prefix use both sides of each proposed root. Strict convexity and the four signs certify exactly two crossings, even on cells where the negative arc is too narrow for a dyadic anchor search. The prefix has no active constraints. Alternating signs enclose a stationary point, hence a minimizer. The outgoing moment is monotone in the last free height since the terminal is fixed. Artificially corrupting the first trial height must fail the test. The suffix is a single proposed active site and its gradient checks require only the two incident cells for the depth at the all-low and all-high corners.

For both the two- and three-rate examples take \(h=999444758,\ r=5,\ L=44,\ R=2\cdot10^{-19},\ P=2.2\cdot10^{-19},\ Q=1.7\cdot10^{-17}\). The third rate is 500. The local bound still applies. Both force errors are below \(2.76\cdot10^{-27}\). With the ten prefix cells and 78 suffix cells we obtain
\[
 .00068311811370103184522720
 < d_{999444760} <
 .00068311811370103184522722 .
\]
This encloses both values separately. It does not prove they are equal. The third pole's other required lag is checked separately in the article. See [the checker](Local.py) and [two precision runs](Local-checks.md). This supplement is a written extension with numerical evidence. The endpoint interpolation and its analytic inputs have not been formalized in Lean. No general successful-box bound is known for arbitrary gaps outside the local test.
