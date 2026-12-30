# A uniform dimension bound for depth recovery

**Theorem 4.** Given \(0<\tau\le1\), each depth \(d_k\) of any positive finite exponential bank can be recovered within absolute error \(\tau\) using a finite convex problem on \(O(1+\log(1/\tau))\) cells. The constants are independent of the target index, rates, amplitudes and number of poles. The initial screen uses moment queries at specified indices. The bound counts retained cells and free heights. Precision, optimizer iterations and evaluation of the bank are separate costs.

We give deliberately conservative constants and an effective finite approximation argument. The preceding corner method permits much smaller certificates when its tests succeed.

## Choice of record

Rounding the tolerance down if necessary, write \(\tau=2^{-a}\) with integer \(a\ge0\). Set
\[
 \Theta=\tau^3/4096,\quad J=20000(3a+13),\quad m=5(3a+13),
 \qquad T=\text{least odd integer at least }J+42+m .
\]
Take \(r\ge1\) least with
\[
 72(T+9)4800^2(3/5)^r \le 10^{-12}\Theta\tau .
\]
Both \(r,T\) are \(O(1+a)\). Odd sites and the origin need no solve. For even \(k\ge2\), return zero if \(q_k<\tau/6\) since \(d_k\le(6q_k)^4\). Otherwise it suffices to work with \(q_k>\tau/12\). For \(k\ge4\) return zero also if \(q_{k-3}>.000729/1.75\), by the sharp drop bound of the fifth supplement. Otherwise use \(q_{k-3}<1/2400\). Each alternative uses overlapping open tests, so equality at a separating threshold needs no exact decision.

Choose odd \(n=k+T\). If \(k<4+2r\), fix height zero at the origin and start there. Otherwise put \(u=k-4-2r\), start at the free height at \(u+1\), and use the linear term \((2q_u-1/2)y_{u+1}\). At the right set \(y_n=0\). Minimize the absolute kernel integral plus the indicated linear term. Keep every interior even tap constraint, using the following deletion rule. For each even \(i\ge k+4\), drop its constraint if \(q_{i-3}>1/600\), or keep it if \(q_{i-3}<1/500\). Either choice is allowed in the overlap. All dropped true depths are zero by the elementary test in Theorem 1. The problem uses at most \(T+4+2r\) cells. Return \(F_k/2\) at a minimum, or its positive part for a numerical trial. Incident gradients alone determine this multiplier because all constrained sites are even.

We bound the effects of changing the incoming data and the terminal separately. With the true terminal fixed, the true solution minimizes with the true input, by the contact equations and complementarity. Finite solutions exist by coercivity. On any common subrecord let
\[
 \mathcal E=\int (K_y-K_z)(\operatorname{sgn}K_y-\operatorname{sgn}K_z).
\]
For a cell of curvature at least \(P>0\), sign disagreement on a set of length \(\mu\) costs at least \(P\mu^3/8\) by the measurable-set lemma in the sixth supplement. Hence for \(P=p(k+1)\), comparing two exact multipliers on a record including both incident cells gives
\[
          |\Delta d_k|\le (32\mathcal E/P)^{1/3}.
\]
Indeed each moment changes by at most twice the disagreement length, and \((a+b)^3\le4(a^3+b^3)\) for nonnegative lengths.

## Left error and the cancellation of the fast scale

When starting at zero there is no left error. Otherwise compare the true and artificial solutions at the common true terminal \(x_n\). End the contracted part at \(h=k-4\) if \(q_{k-2}>1/4800\). Alternatively use \(h=k-2\) if \(q_{k-2}<1/2400\). These alternatives overlap. In the latter case take the extra pair of Theorem 3. In both cases, with \(b=h+1\) and \(\rho=(3/5)^r\), the incoming coefficients at the join are \(w-1/2,w'-1/2\) with
\[
 0<w,w'\le6q_h,\qquad |w-w'|\le6q_h\rho .
\]
The common suffix starts at \(b\). Let \(z\) denote the artificial heights with true terminal. Adding the two variational inequalities gives
\[
        \mathcal E_1\le |w-w'|\,|x_b-z_b|
\]
on the suffix, since each multiplier difference times the corresponding slack difference is nonpositive.

We need a local height bound. If \(z_b>0\), then \(0<\alpha_b=1-w'-D_{b+1}<1\), because \(0\le D_{b+1}=F_{b+1}/2\le1/2\). Thus there is a root in the first cell. If \(z_{b+1}\ge0\), it gives \(z_b\le m_b\). Otherwise \(z_{b+2}>0\), since a nonpositive next height would give \(F_{b+1}<0\). Retaining the even tap at \(b+1\) gives \(z_b\le2m_b\).

For \(z_b<0\), compare with zero interior heights, keeping terminal \(x_n\). This trial is feasible since \(M_{n-1}\ge2m_n\ge x_n\) by monotonicity of the density and the unit area of the hat. The absolute integral of the interpolant telescopes from below by \((|z_b|-|x_n|)/2\). The absolute integral of the curvature correction on cell \(j\) is at most \(m_j/2\), by integrating the Green function. Thus
\[
 (1-w')|z_b|\le |x_n|+\sum_{j=b}^{n-1}m_j
       \le (2+n-b)m_b .
\]
Here the negative terminal bound is \(-x_n\le m_{n-1}\) when \(x_n<0\), by the neighboring tap. Since \(1/(1-w')\) is slightly above one, for the negative case we explicitly retain that factor. With \(0<x_b\le2m_b\), \(n-b\le T+3\) we get
\[
 |x_b-z_b|\le 2(T+9)m_b .
\]
By monotonicity \(q_hm_b\le m_{b+1}\le4800^2 m_k\), with the last inequality using \(q_{k-2}>1/4800\) when \(h=k-4\) and equality of the moment indices when \(h=k-2\). Moreover \(m_k=m_{k+1}/q_k\le6P/\tau\). Thus
\[
 \boxed{\quad \mathcal E_1/P \le
 72(T+9)4800^2\rho/\tau \le 10^{-12}\Theta .\quad}
\]
The uniform estimate follows from the product of the small incoming moment and the local height scale. Bounding the height by the density at the start alone would introduce a dependence on the largest rate.

## Right error and the slow tail

Keep the artificial incoming data and compare the exact minima with terminals \(x_n\) and zero on the entire retained record. With a fixed origin use the actual left endpoint for both. The energy satisfies
\[
 \mathcal E_2\le |x_n|\,|\Delta(B_{n-1}+D_{n-1})|
       \le1.5p(n-1).
\]
Indeed summation of the gradient differences times height differences gives the sum of multiplier differences times slack differences, plus the displayed boundary term before taking absolute values. The multiplier term at the end is needed because the last even constraint includes the terminal. Each multiplier belongs to \([0,1/2]\) and each sign moment to \([-1/2,1/2]\). If \(p(n-1)\le\Theta P\) this suffices.

Otherwise there is an \(s\in[k+1,k+J]\) with \(p(s+1)\ge(1-1/20000)p(s)\). Indeed \((1-1/20000)^J<\Theta\). By log convexity this persists thereafter, and \(q_j\ge1-1/20000\) for \(j\ge s\). Thus no retained constraint has index at least \(s+3\). Let \(H=s+41\). The slow-tail proof of the sixth supplement bounds the deviation of the true kernel from \(p(j)(3/32-t(1-t)/2)\) on each cell \(j\ge H\) by \(.002p(j)\). Its roots lie strictly in \((.241,.259),(.741,.759)\), since \(.009\cdot.491/2>.002\).

On these cells through \(n-1\), the curvature is at least \(p(n)>.999\Theta P\). The left error estimate gives disagreement length at most \(2(10^{-12}/.999)^{1/3}<.001\) between the true solution and the artificial one with true terminal. When using the fixed origin there is no disagreement. Strict convexity now puts the latter roots inside \((.24,.26),(.74,.76)\). Indeed the negative intervals differ in length of symmetric difference by less than .001 and must overlap.

We may therefore use this artificial solution as the tested one in the geometric terminal comparison of the sixth supplement. To recall the argument, if the energy through \(H\) is positive, the truncated energy through each subsequent knot \(j<n\) is at most \(-v_j\Delta A_j\), with \(v_j\) the height difference in the same orientation. The common starting term cancels, the constraint terms are nonpositive and there are no constraints near the cut. Thus \(v_j\Delta A_j<0\). The one-cell comparison forces \(|v_{j+1}|>(5/4)|v_j|\). Consequently the energy through \(H\) is at most
\[
 |v_H|\le (4/5)^{n-H}|x_n|\le(4/5)^m P\le\Theta P .
\]
The zero-energy case needs no comparison. Both incident cells of \(k\) are before \(H\). This proves a right error energy at most \(1.5\Theta P\) on the needed cells in either case.

## A finite accuracy guarantee

Each of the two depth errors is below \(\tau/4\). A feasible trial within \(\Theta P\) of the zero-terminal minimum adds at most \(8\Theta^{1/3}=\tau/2\). For this last estimate the midpoint Jensen gap is the integral of the smaller absolute kernel on the disagreement set and is at most half the objective gap. Split that set on each cell according to which magnitude is smaller. The measurable-set lemma bounds the integral below by \(P\mu^3/128\). The two sign moments give the stated bound. The strict margin in the first two errors allows outward evaluation.

For completeness this is an effective finite optimization criterion for computable positive bank data. Let \(U=\sum m_j/2\) over the retained cells and let \(\theta=2q_u\) or \(1/2\) for a fixed origin. If \(I\) is the absolute integral of the linear interpolant, the terminal is zero and \(I\ge |y_{u+1}|/2\) at a free start. The objective is at least \(\theta I-U\), so comparison with zero gives \(I\le2U/\theta\) at a minimum. Each knot magnitude is at most \(4I\) by integration of a single affine cell. Enclose the resulting finite cube by a rational one. For an upper bound enumerate strict feasible rational trials, dense up to mixing with zero because every hat mass is positive. For a lower bound subdivide the cube, discard boxes with a certified violation and bound the objective on each remaining box by its midpoint value minus the sup radius multiplied by one plus the cell count, with outward errors. The Lipschitz bound follows by linear interpolation and the starting term. Use successively finer grids and vanishing evaluation errors. Any persisting sequence of boxes has only feasible limit points by continuity of the slacks. Compactness gives convergence of the lower bounds. Cell integrals are computable by bounded-derivative quadrature and sign moments by subdivision, since each strictly convex kernel has at most two zeros. This proves termination for positive accuracy. Exact width ties remain a separate issue.

The number of candidate depths needing individual solves after screening is at most \(2(N-1)\). The theorem bounds the dimension per site even when locations are arbitrarily far apart. It does not make the exhaustive search a practical optimizer.

# A remote example outside the old test

The old fast-pair test required \(q_h\le10^{-6}\) plus a restriction involving an earlier lower bound and an upper bound on pair sensitivity. The new log estimate works for the bank
\[
 p(t)=e^{-.001t}+2^{18743180076}e^{-13t}
\]
up to common normalization. Every moment ratio exceeds \(2\cdot10^{-6}\) by the largest rate alone. The sole remaining candidate is \(k=999444760\).

In paired.py put \(B=k-1,\ h=B-3,\ b=h+1\). Retain fourteen ordinary pairs up to \(b\), then two more cells to \(B\). At the true height at \(b\) the difference \(X_h-G(x_b)\) is a scalar of magnitude at most \(3q_h(.6)^{14}<5.32\cdot10^{-9}\). Freeze this unknown scalar and add its linear term at \(b\). With the true terminal at \(B\), the artificial prefix minimizer up to \(b\) can then be joined to the true last pair by stationarity. The outgoing sign moment at \(B\), including the last multiplier, is nondecreasing in the terminal for each fixed correction.

At each of the two proposed heights at \(B\), certify the preceding 30 cells using two alternating corners. At the perturbed row take the largest correction on its low face and the smallest on its high face. All even slacks are checked throughout the box, and the two roots of each corner cell are bracketed by signs on both sides. The outgoing values at the last free knot give an enclosure at each proposed terminal. These bounds suffice for the 36-cell suffix calculation. Indeed the actual outgoing value is a nondecreasing function of the terminal for the frozen correction. Interpolate its values at the two proposed heights and the true one in increasing order, extending constantly outside. At coincident arguments the values agree. Integrate the resulting continuous monotone function, after subtracting \(1/2\), to obtain a convex boundary potential. Its derivative agrees at the true height and satisfies both endpoint tests. The four-corner argument of the previous supplement applies without presuming that the true height lies between the probes.

The added linear correction preserves coercivity here. If \(I\) is the integral of the absolute interpolant, \(|y_b|\le4I\) and \(4(5.32\cdot10^{-9})<2q_u\). The resulting enclosure is
\[
              .00060697<d_{999444760}<.00060703 .
\]
There are 66 distinct retained cell positions. The two probes reuse the same incoming positions. The optional pairfit.py only generates a suffix trial. The checker uses outward ball arithmetic for the validation, and rejects four corrupted prefix trials. This example and the conservative dimension theorem serve different purposes. The short calculation verifies a specific successful trial. The theorem supplies a fallback dimension for all banks.

For comparison, dimension.py gives \(r=249,\ T=1460407\) for absolute error \(2^{-20}\). The general fallback then uses at most 1460909 cells. Almost all of them come from allowing an arbitrary slow tail. The 66-position test above already gives smaller error on this bank.
