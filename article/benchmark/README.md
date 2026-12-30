# Matched-budget filtering experiment

This companion compares explicit linear rules in the steady full-history model of the paper. It certifies the shifted risk $H$ after assembling the taps and bounds the unrestricted shifted minimax risk $R$ independently. The reported relative excess is $H/R-1$. For each problem and budget the rates, phases and noise width are common. The algorithms may use different amounts of storage.

## Quick check

Use Python 3.12 with python-flint 0.9.0. From this directory, run

~~~sh
python -B check.py
~~~

The verifier replays all 102 rows in [certified.csv](certified.csv) and [hardware.csv](hardware.csv), including the affine-moment checks and the strict comparisons specified in [check.py](check.py). It needs no LP solver or external data. With the recorded software configuration, expect four PASS lines. The standalone risk replay took about ten seconds on a Core Ultra 9 275HX. Floating-point suggestions for integration cuts can differ across systems. For an independent run, print the interval endpoints and compare their overlap and the strict orderings if the printed final digits differ.

~~~sh
python -B verify.py standard UCZ
python -B realize.py standard PCN
~~~

To generate fresh proposals in a new directory, install NumPy 2.3.5 and SciPy 1.18.1 as well. Choose a directory that does not already exist.

~~~sh
python -B propose.py fresh
python -B verify.py fresh
python -B realize.py fresh
~~~

The [proposal generator](propose.py) uses SciPy's HiGHS dual simplex interface. Only the proposed knot heights and the states of a lower witness are trusted as input numbers, with feasibility checked independently. Each stored JSON float is interpreted as its exact binary64 value after Python parsing. The resulting rule uses the mathematical exponentials and real arithmetic. The published enclosures do not budget a device's finite-precision state updates.

## Cases and methods

The [case definitions](cases.py) use two poles with equal gains. Read each three-letter name by position.

| Position | Values |
|---|---|
| 1 · phases | U for $\{0\}$, P for $\{0,1/20,2/5\}$ |
| 2 · rates | C for $(1/8,1/4)$, V for $(1/16,1/8)$, S for $(1/8,1)$ |
| 3 · width $D=2A$ | Z for $0$, N for $1/160$, H for $1/16$ |

The seven selected cases are UCZ, UVZ, USN, PCZ, PCN, PCH and PSN. The numerical suffix of a method denotes $B$. Take $k=B/8$. The observation error itself has bound $A$.

* **D** applies disjoint length-$B$ windows. The first uses the bank and all subsequent windows use separate pole designs with their exponential translations.
* **O** uses the quintic overlap, with a mixed prefix on $[0,5k]$ and two translated tail windows on $[4k,5k+1]$.
* **C** uses just one mixed solve on $[0,5k]$ for the septic cutoff. Each pole adds the capped heights $\min(3p_i(j)/32,M_{i,j-1}/2,M_{i,j+1}/2)$ in the paper. Entries S in the proposal JSON files refer to this shared septic prefix solve.
* **S** in the CSV is an additional cutoff diagnostic. It retains the same septic prefix and adds $3\chi(j)/32$ times the part of the density with rates at most $1/8$ only for $j\ge 4k+10$. This variant is tested for $B\ge32$.
* **linear** sets every kernel height to zero, integrating the affine interpolant exactly. **shape** uses the trial heights $\rho(j+a)q_a$ except at zero. The shape vector is $3/32$ on U and $(63,35,63)/3200$ on P. Both competitors reproduce affine signals.
* **ref** is the direct long-window comparison. Its interior prices come from a single joint LP with zero final witness position and speed. Its endpoint and later prices are zero, so the distant tail uses linear interpolation. The independent feasible lower witness uses the same horizon, 160 periods for C and S banks, 320 for V. The reference has its own budget and does not compete in the matched-budget rankings.

## What the data show

At both $B=32$ and $64$ in all seven cases, O has smaller shifted risk than D. On all three integer-grid cases C also improves on O at those budgets. For UCZ at $B=64$, the certified relative excess lies in $[2.3828,2.3831]\,10^{-5}$ for D, $[4.6182,4.6430]\,10^{-7}$ for O and $[2.7419,2.7668]\,10^{-7}$ for C.

Finite budgets matter. For UCZ at $B=16$, D beats O, and the simple shape rule beats C. At $B=128$, O beats C in that case, even though both are close to the optimum and the bounds on their relative excess overlap. This comparison uses disjoint intervals for $H$ itself. The numerical designs solve local problems inexactly. Large budgets can expose the local proposal error. The examples neither estimate the worst-case exponents nor give a uniform ranking.

## How the interval check works

For a finite window on a gap $[x,x+h]$, the LP uses knot positions and velocities and a piecewise constant acceleration in $[-1,1]$. The two equalities impose its endpoint position and velocity. The objective integrates against a polynomial approximation of the local density in a normalized coordinate. Each initial gap has eight equal subpanels. Refinement targets fractional controls, transitions and sign discrepancies at endpoints. The cap is seven LP rounds on the integer grid and five on P, with six for the P reference. The prices are scaled equality multipliers. Approximation and LP tolerances affect the quality of these suggestions. They are absent from the subsequent proof of the costs.

[verify.py](verify.py) uses 180-bit Arb ball arithmetic. Given any zero-ended proposed prices, it assembles the actual full-density knot heights $Q$, including all discounted translates. On C the septic hat integrals follow from $J_0=1-e^{-\lambda}$ and $J_d=dJ_{d-1}/\lambda-e^{-\lambda}$ for $J_d=\int_0^1 t^d\lambda e^{-\lambda t}\,dt$. A height is geometric per pole from $5k+2$ onwards. Interpolation at the knots with $K''=\rho$ uniquely specifies the continuous kernel. Each tap is the drop of slope, with initial tap $-K'(0+)$. The kernel is zero at the origin and decays exponentially at infinity. Integration by parts gives both affine moments. The code also independently reconstructs them in [realize.py](realize.py).

On each integration panel of width $w$, let $J=\int K$. A chord bounds $K$ above and either endpoint tangent bounds it below. Let $P,N$ bound the maxima of the positive and negative parts from those lines. Then

$$
 |J|\ \le \int |K|\ \le |J|+2w\min(P,N).
$$

The signed integrals use exact exponential antiderivatives enclosed in balls. Floating suggestions merely subdivide the panel. The cuts are sorted as exact rationals and cover the whole gap. Let $S$ bound the sum of absolute knot heights from period 512 onwards by summing the geometric sequences. With mesh gaps at most one, the remaining curvature cost is at most $S+\int_{512}^\infty\rho/8$. Indeed the interpolated heights cost at most $S$, and the sag of the convex kernel on a gap costs at most the gap mass times $h^2/8$. The remaining noise charge is at most $D(4S+|Q_{\rm prev}|)/h_{\min}$ by bounding each price difference in the slope jump. The density hat masses are nonnegative. The two estimates include the knot at period 512. The noise columns bound $D\sum(-\beta)_+$, with the entire last reserve allowed on the upper side. The independent analytical interpolation value must lie in the linear rule's enclosure.

For the lower witness, clamp nodal heights to $[-D,0]$ and contract heights and velocities together. On each gap of length $h$, exact rational arithmetic verifies admissibility of a $+1,-1,+1$ acceleration with a middle interval of length $(h+v_l-v_r)/2$. Its center is chosen to hit the right height. Both terminal values vanish, so extending by zero gives a feasible global witness. Its integral against the physical density gives a lower bound for $R$. The smallest upper bound on $H$ over all available rules supplies a common upper bound for $R$. Each printed endpoint rounds outward. The widths of the seven $R$ intervals relative to their lower endpoints are below $3\,10^{-8}$.

## Storage and execution

Let $m$ be the phase count, $s$ the shift in periods and $n$ the number of prefix samples. Use $s=B$ for D and $s=1$ otherwise. For D, O and C respectively, $n=mB+1$, $(5k+1)m+1$ and $5k+3$. In this paragraph $n$ counts samples, not poles. The tail is a sum of two geometric sequences for each of the $ms$ positions in a block. Each uses a distinct known ratio $e^{-s\lambda_i}$. The script obtains the two amplitudes from two consecutive blocks and checks the next alongside the exact affine identities, using interval arithmetic. The geometric extension follows analytically from the heights, whose phase vectors scale by pole beyond each cut.

A direct update computes one length-$n$ prefix dot product. Add both states from $s$ periods earlier. To prepare future outputs, update each state by multiplying its delayed value by its ratio and adding a dot product on the last $ms$ entries of the current prefix, with the corresponding tail amplitudes. Thus the stored inputs include $n$ observations (including the current one), supplemented by $2s$ delayed scalars. An update uses $n+2ms+2$ multiplications and $n+2ms+1$ additions before sparsity simplifications. At UCZ, $B=64$, the counts of inputs, delayed states and multiplications are $(65,128,195)$, $(42,2,46)$ and $(43,2,47)$ for D, O and C. This is a cost of the stated implementation, with no minimality claim.

[Timing measurements](standard/timing.json) on an Intel Core Ultra 9 275HX report seconds for generating local LP proposals only. They exclude imports, serialization, verification, the closed-form tail assembly, and online execution. Each timing is one observation, with the scientific software versions recorded. The exact stored proposals were reproduced in a second full run on the same installation. Changing versions may change LP proposals and printed final digits.
