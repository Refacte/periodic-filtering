# Sharp clipping on the integer grid

Supplement to the finite duality lemma. This result uses the KKT construction in the first paragraph of that lemma. The finite duality, global optimizer, strict sample bound and sharpness family now have Lean proofs. See [FiniteDual](../lean-risk/FiniteDual.lean), [Isolate](../lean-risk/Isolate.lean) and [SharpGlobal](../lean-risk/SharpGlobal.lean). The companion [nonincreasing-density theorem](Monotone.md) gives a smaller sharp constant for finite restrictions of exponential banks.

**Theorem.** Sample at every integer of $[0,N]$, $N\ge 1$, with no extra phases. Let $p$ be continuous and positive throughout the open interval. In the finite problem with $-D\le g(i)\le 0$ and $\operatorname{Lip}(g')\le 1$, one has
\[
 C_D(p)=C_{\min(D,1/16)}(p).
\]
Every depressed sample of the optimizing witness from the finite duality lemma is isolated, lies at distance at least two from either endpoint, and has depth strictly less than $1/16$. The uniform threshold $1/16$ is sharp for this class of finite densities, already on $[0,4]$. The lower examples are positive piecewise linear densities. They fall outside the decreasing exponential bank class. The argument here makes no sharpness claim for the narrower family or for extra sampling phases.

## Geometry and proof

Write $z_i=g(i)$ and $\beta_i$ for the tap at $i$. Use the minimizer kernel $K$ and maximizing witness $g$ from finite duality before any clipping. Thus $K(0)=K(N)=0$, $K''=p$ in each open cell and
\[
 K'(i-)-K'(i+)=\beta_i,\quad -K'(0+)=\beta_0,\quad K'(N-)=\beta_N .
\]
We have $z_i\le0$, $\beta_i>0\Rightarrow z_i=0$, $g''=\operatorname{sgn}K$ a.e., and $g$ is continuously differentiable. Put $h_i=(1-|x-i|)_+$. Twice integrating the unit hat yields
\[
 z_{i-1}-2z_i+z_{i+1}=\int h_i\,\operatorname{sgn}K,\qquad 0<i<N. \tag{1}
\]
Every interior upper contact $z_i=0$ satisfies $|g'(i)|\le1/2$ by the Taylor inequalities at $i\pm1$. No such derivative bound at an outer endpoint is assumed.

**Endpoints.** At least one contact exists because $\sum\beta_i=\int p>0$. If $z_0<0$, let $j$ be the first upper contact. The intervening negative samples force nonpositive taps. Thus $K$ is strictly convex on $[0,j]$ with initial right derivative $-\beta_0\ge0$, so $K>0$ on $(0,j]$. In particular $j<N$. Then $g''=1$ on the last unit cell and $g(j-1)=1/2-g'(j)\ge0$, impossible. Reflection gives $z_N=0$.

**Blocks.** Let $r,s$ be consecutive upper contacts with $s-r\ge2$. Strict convexity of $K$ on $[r,s]$ follows from $p>0$ and $\beta_i\le0$ at every intervening knot, including a possible zero tap. If $r$ is interior, then $K$ is negative somewhere on $(r,r+1)$. Otherwise the sign is positive a.e. by strict convexity and $g(r+1)=g'(r)+1/2\ge0$. The same argument works at an interior right contact $s$. If $r=0$, a negative point anywhere in the block forces negative values arbitrarily close to $r$ by convexity and $K(0)=0$. Similarly at $s=N$. If both contacts are outer, strict convexity gives negativity everywhere between. Thus both boundary cells contain negative points.

If $s-r\ge3$, strict convexity implies $K<0$ on $[r+1,s-1]$. Every intermediate knot therefore has an adjacent cell with wholly negative sign, whose half-hat integral is $-1/2$. The other half-hat contributes at most $1/2$. By (1) the second differences are nonpositive throughout the block. A discretely concave sequence with zero endpoints is nonnegative, contradicting depression. Thus $s-r=2$. In this case the two negative points imply $K(r+1)<0$. If either $K(r)$ or $K(s)$ is nonpositive, one whole cell is again negative and (1) contradicts $z_{r+1}<0$. Thus both outer kernel values are positive and both contacts are interior.

**One depressed sample.** Put $d=-z_{r+1}>0$. Convexity gives positive pieces of lengths $a,b\in(0,1)$ measured inward from $r,s$, with negative sign between. Since the hat of the middle knot increases from zero on either outer piece, (1) reads
\[
 2d=a^2+b^2-1.
\]
The first step has
\[
 -d=g'(r)+\int_0^1(1-t)\operatorname{sgn}K(r+t)\,dt
    =g'(r)+1/2-(1-a)^2\ge -(1-a)^2.
\]
Reflection gives $d\le(1-b)^2$. Hence $a,b\le1-\sqrt d$ and $2d\le2(1-\sqrt d)^2-1$, giving $d\le1/16$. In fact $g'(r)>-1/2$. Equality of the derivative would require $g''=-1$ a.e. on the preceding cell, since $g(r-1)\le0$. This is impossible by continuity and $K(r)>0$. Thus $d<1/16$. The witness already belongs to the smaller feasible set, proving the claimed equality by nesting.

## Sharp example and a strict quantitative gap

Let $0<\delta<1/32$ and
\[
 a=3/4-\delta+\delta^2/2,\quad h=1-a,\quad d=a^2-1/2,\quad
 r=1-\delta,\quad C=(1-h^2)/2,\quad A=C/\delta,\quad B=(A-1/2)/(2-r).
\]
Then $a>23/32>1/\sqrt2$, $d>0$, $B>0$, and $d\uparrow1/16$ as $\delta\downarrow0$. Define
\[
 K(t)=
 \begin{cases}
 t(t-r)(A+B(1-t)), &0\le t\le1,\\
 ((t-2)^2-h^2)/2, &1\le t\le3,\\
 K(4-t),&3\le t\le4 .
 \end{cases}
\]
The values match since $\delta A=C$. On the open outer left cell $K''=2A+2B(1+r-3t)=1+6B(1-t)$, and centrally $K''=1$. Reflect the left expression on the right. This defines continuous strictly positive $p$ on $[0,4]$. The initial derivative is $-r(A+B)<0$, and $K'(1-)>0$ because the cubic is strictly convex and increases on $[r,1]$. Thus $\beta_0>0$, $\beta_1=K'(1-)+1>0$, $\beta_2=0$ and the other two taps are the reflected positive ones. No signed penalty is incurred.

Let $g$ have second derivative $\operatorname{sgn}K$ a.e., with $g(0)=g(4)=0$. This uniquely fixes its affine freedom. The sign is positive on the lengths $\delta$ and $a$ immediately to the left and right of $1$, respectively, and on their reflections at $3$, negative elsewhere a.e. At knot $1$ the right side of (1) is
\[
 (-1/2+2\delta-\delta^2)+(1/2-(1-a)^2)
 =2\delta-\delta^2-(1-a)^2=-d
\]
by the definition of $a$. At knot $2$ it is $2a^2-1=2d$ and at $3$ it is $-d$. The nodal values are therefore exactly $(0,0,-d,0,0)$ by uniqueness of second differences with fixed endpoints. This is feasible for $D\ge d$, and integration by parts gives
\[
 \int p g=\sum \beta_i g(i)+\int K g''=\int|K|.
\]
The last expression is also an upper bound for every feasible function at any width.

For $D<d$ write $\Delta=d-D>0$. Any feasible $f$ obeys
\[
 \int h_2(\operatorname{sgn}K-f'')
 =2d-f(1)+2f(2)-f(3)\ge2\Delta.
\]
Thus the unweighted integral of $|\operatorname{sgn}K-f''|$ on $[1,3]$ is at least $2\Delta$. On deleting the two switch neighborhoods of radius $\eta=\Delta/8$ around $2\pm h$, we lose at most $8\eta=\Delta$ because the integrand is bounded by $2$. On the remainder one has $|K|\ge \eta h/2$ by the factored quadratic. Using nonnegative taps gives
\[
 \int|K|-\int p f
 \ \ge\ \int_1^3 |K|\,|\operatorname{sgn}K-f''|
 \ \ge\ h\Delta^2/16>0 .
\]
This excludes even a sequence of smaller-width witnesses approaching the same value. No compactness or converse KKT argument is needed for sharpness. Normalizing the density by a positive scalar multiplies the values and gap by that scalar and leaves all widths unchanged.

## A second endpoint argument

Here is the discrete argument used for the Lean proof. Suppose $z_i<0$, yet $K(i)\ge0$. The tap is nonpositive. In the interior the jump identity implies that at least one outward kernel derivative is nonnegative. At an endpoint the single outward derivative equals $-\beta_i\ge0$. Follow that direction. Strictly positive curvature makes the kernel positive on the next open cell and gives a strictly larger positive value at the next knot. This knot cannot be an endpoint. If it is an upper contact, its second difference is strictly negative because the preceding sample in the walk was negative. Yet the adjacent full positive half-hat contributes $1/2$ and the other contributes at least $-1/2$. Thus the new knot is depressed. Its nonpositive tap preserves the positive outgoing derivative. Iteration contradicts finiteness and zero endpoint heights. In particular every depressed knot has negative kernel height. This proof works with zero taps throughout the walk.

## A stronger strict gap

The following perturbation is the one certified in Lean. Decrease just $K(2)$ by $\epsilon=h s$, where $s=(d-D)/3$ and $0\le D<d$. This introduces exactly $2\epsilon$ in total negative tap mass. On the left central cell in local coordinates $t$, the kernel changes by $-\epsilon t$. Up to $a-s$ the old parabola is at least $h s$ since $1-t\ge h+s$. Here the cost changes by $-\epsilon t$. On the rest its increase is at most $\epsilon t$. By reflection the combined change in the two cell norms is at most
\[
 -2\epsilon\big((a-s)^2-1/2\big)\le -2\epsilon(d-3s/2).
\]
Adding $2D\epsilon$ bounds the change in the full cost by $-h(d-D)^2/3$. Thus choosing $\delta=(1/16-D)/4$ makes $d-D>(1/16-D)/2$ and gives
\[
 C_{1/16}(p)-C_D(p)>(1/16-D)^2/48 .
\]
This quantitative gap uses the displayed unnormalized density. The clipping threshold is unchanged under positive scaling.

For a mass-one example put $L=1/16-D$ and keep $\delta=L/4$. The integral of $p$ over the record is $M=4+6B$. Since $C<1/2$,
\[
 M\delta<4\delta+3(1-\delta)/(1+\delta)\le3
\]
by $\delta<1/32$. The feasible set is independent of $p$. Dividing the gap by $M\le12/L$ gives the normalized separation
\[
 C_{1/16}(p/M)-C_D(p/M)>L^3/576 .
\]
This bound need not be the best dependence on $L$.

**Uniqueness on the sampled interval.** For any maximizing signal and any fixed minimizing kernel, the two inequalities in the integration bound must be equalities. Each nodal slack and the integrated slack are nonnegative. Hence complementarity holds and the second derivative equals the sign of the kernel almost everywhere, since each cell has at most two zeros. The endpoint proof therefore applies to every maximizer. Two maximizers differ by an affine function vanishing at both endpoints and agree on the whole record. This also handles $N=1$. Extensions past the record can differ.

At $D\ge1/16$, every minimizing kernel has nonnegative taps. A negative tap would require $z_i=-D$, which the strict bound excludes even at equality. Its cost is then independent of the width, so it minimizes for every width at least $1/16$. The same conclusion holds at any improved threshold proved by a strict depth bound. In particular the comparisons below concern the value. We do not assume uniqueness of minimizing heights.

## Exact threshold for an individual record

Solve once at width $W=1/16$. For any minimizing heights $x$ use the associated witness with samples $z$. Equivalently, solve the second-difference equations with these kernel signs and zero endpoints. Put $\tau=\max_{0\le i\le N}(-z_i)$. Then $0\le\tau<W$ and for every $D\ge0$,
\[
 C_D=C_W
 \quad\Longleftrightarrow\quad D\ge\tau
 \quad\Longleftrightarrow\quad
 \text{some minimizing filter at width $D$ has all taps nonnegative}.
\]
Indeed the chosen heights have nonnegative taps, so they cost $C_W$ at every width. The witness is feasible if $D\ge\tau$, proving optimality there. Conversely if the values agree, these same heights minimize at $D$. Their stationary samples are determined by the kernel signs and zero endpoint values. Subtracting the two systems gives a sequence with zero second differences and zero endpoints. Thus the samples are the original $z$, which forces $D\ge\tau$. Finally any nonnegative minimizing filter at $D$ has unchanged cost at $W$, proving $C_D\ge C_W$. This proves the equivalences.

Below $\tau$ every minimizer has a negative tap. Above $\tau$ all minimizers have nonnegative taps, since a negative tap would strictly reduce the cost on lowering the width to $\tau$. At equality only existence is asserted. The value increases strictly up to $\tau$. For $D_1<D_2<\tau$ use a minimizer at $D_2$ as a cheaper trial at $D_1$. The case $D_2=\tau$ follows from the first equivalence. In particular $\tau=0$ on every record of at most three cells. This test concerns an exact solution. Near a zero tap, evaluating signs in floating point needs separate error control.

The equivalences are checked in [Plateau.threshold](../lean-risk/Plateau.lean).

## Checks and limits

- Equation (1) uses the second difference of the witness, with positive sign on each neighboring ordinate. The kernel jump has the opposite orientation. In particular the center value $-d$ gives $+2d$ in (1).
- The $-1/2$ argument is restricted to complete unit half-hats. Extra phases would give unequal areas and the same cancellation would fail.
- The endpoint argument uses the signs of the outer taps separately. It never bounds a one-sided endpoint derivative of the witness by $1/2$.
- No differentiability of $p$ at the joining knots is required. The cubic has positive second derivative down to exactly $1$ where it meets the central curvature. The limiting singular example at $\delta=0$ is unnecessary and is not used.
- The upper proof uses an optimizer for the finite dual problem as in the paper. It imposes no monotonicity or normalization on $p$. The lower examples establish sharpness only for this broader class.

The script cliptest.py checks 669 sharp examples by exact rational integration. It propagates the witness from its signs through the half interval and verifies the nodes, matching derivatives and value identity before reflection. See the [unit-mass separation](../lean-risk/UnitSharp.lean) and [the earlier conditional Lean argument](../lean-risk/ClipDepth.lean).
