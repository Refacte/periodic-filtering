# Theorem 4 • Explicit witnesses for uniformity

This note is part of the review of §4. It explains how to satisfy the quantitative tests in the Lean interfaces on paper. Reading the proof here is necessary. The Lean driver does not construct all these witnesses. Constants below deliberately favor easy verification over a useful crossover budget.

## Records and references

Use the article notation. Take $\alpha=2^{-17}$, terminal length $L_0=2^{17}$ and $k\ge2^{25}$. The two slow reference densities at the integers are $s$ and $bs$. The actual curvature of each cell includes the fast part. The finite record ends at $N=5k$. For the full record take $w=1$ and $d_j=k$. For the finite one take $w=b$ and $d_j=\min(k,N-j)$ for $j<N$, and pad its density and heights by zero from $N$ on. On the padded cells the arbitrary-argument cost remains the norm of a chord. The left endpoint of the first padded cell carries the incoming tap, including its half hat. Set the price to zero before $k$ and at and after $N-L_0$ on the finite record. In particular price 0 is zero on both records.

Use the slow subbank for the set in Allowance.Majorant, and $u_j=1/d_j$ before the end, zero after it. Put $w_j=w(j)$. The bound $w_j u_j^4\le35/k^4$ follows from $F(z)\le35 z^4$. For positive $A_j=w_j s(j)$ use the same $T_j$ as in Lemma 5. The quantity charged in Variance.loss is exactly $T_j^2/A_j$. On the zero scale use zero loss. The zero-scale proof needs no division. Define
\[
 G_j=\rho_{\rm fast}(j),\quad H_*=105(L_0+1)^4 S/k^4,\qquad
 e_j=8G_j+16H_*{\bf1}_{[N-L_0-1,N-1]}(j).
\]
For the full record omit the indicator term. We can use
\[
 L=19660800\cdot512^2,\quad M=3072\alpha^{-4}+1680(L_0+1)^5,\quad
 r_j=L\,\mathrm{loss}_j+e_j .
\]
The fast sample dominates the full fast cell mass, the fast supremum and the corresponding prefix quantities. By geometric summation
$\sum_{j\ge k}G_j\le e^{-\alpha(k-1)}S\le384\alpha^{-4}S/k^4$.
The indicator contains $L_0+1$ integers. This proves the extra budget $MS/k^4$. The independent variance bound is $3352 S/k^4$. The latter is **only** the variance part before multiplying by $L$.

## Interior tests

On the transition use $b(x)=F((N-x)/k)$. For $0<z\le1$,
$z^4\le F(z)$, $F'(z)=140z^3(1-z)^3$, $|F''(z)|\le420 z^2$, and $0\le zF'(z)\le4F(z)$ by the decreasing quotient. These facts also work across the left join with the constant extension. On a regular cell $[j,j+1]$ we obtain
\[
 |w'(j)|\le4 w_j/d_j,\quad
 |w'|\le140w_j/d_j,\quad |w''|\le420 w_j/d_j^2 .
\]
Write $A(x)=w(x)s(x)$ and $a=A'(j)/A_j$. Cauchy–Schwarz with weights $w_j c_i\lambda_i e^{-\lambda_i j}$ gives $A_j a^2\le16 T_j$. Differentiating twice and using monotonicity of each exponential gives $|A''|\le420 T_j$ on the cell. Thus $T=512 T_j$ works, with $T/A_j\le512(2/2^{17})^2\le1/131072$. Consecutive slopes have the bound in the paper. On the last regular cell $|a|\le5/2^{17}<1/16384$, so suppressing the right slope is allowed at the enlarged normalized tolerance.

On the support of a regular site's symmetric hat the ratio of the slow density to $A_j$ is bounded below by $e^{-\alpha}(1-1/d_j)^4$ and above by $e^\alpha(1+1/d_j)^4$. These inequalities follow from the decreasing quotient for the extended $F$ and monotonicity of the exponential factors, also when $d_j=k$ and the support crosses the join. The bounds are within $[4/5,2]$ for our choices. In particular the tap is at least $(4/5+2q-4q)A_j>A_j/2$. The fast contribution to the hat is nonnegative. This proves the first branch of Edges.margin without using cancellation.

## Terminal tests

For $N-L_0-1\le x\le N$, $s(x)\le e^{\alpha(L_0+1)}s(N)<3S$ in the nonempty slow case. Hence $b(x)s(x)\le H_*$. On the last regular cell the price cost is at most $307200H_*/16384^2$ plus the fast error $G_j/4$. At an exterior cell the total zero-height cost is at most $(H_*+G_j)/8$ by the Green bound, making four times this cost plus four times both endpoint scales smaller than the allowance. Both prices vanish. At terminal centers $i=N-L_0,\ldots,N$ the absolute reference tap is at most $G_{i-1}+G_i+(2+4q)H_*$. Together with the three neighboring scales, with multiplicities $1,2,1$, this meets the second branch of Edges.margin with $r_{i-1}+r_i$. Beyond the cut zero scales and zero hats suffice. With no slow poles use the same exterior proof on every cell, with zero scales, nonnegative hat masses, and both prices zero.

## From the analytic tests to recovery

For the chord input use $4\,\mathrm{cell}_j(0,0)+|P_j|$. Its tail from $k$ on is at most $(1/2+q)S\le64R$. Chord domination, summable hats, summable arrays and their shifts give summable rows. For Exhaustion.Records use the incoming integral of $t\rho(n+t)$ at the terminal knot $n+1$. This is between zero and the full hat there. The cost is Lipschitz in the right endpoint by integration of the right linear hat. Lemma 2 supplies the finite clipped minima and convergence, including the prefix minimum at both widths. The alternating parabolas used in §4 are admissible at any width, with opposite one-sided arcs but matching slopes. This gives the witness input for CheapBank. The zero-height trial uses the nonnegative Green function of the negative second derivative on a unit interval, integrated in its first variable, $t(1-t)/2$. The separate unit bump gives $S\le32R$.

Finally $6C/(c+6C)=1-1/394753$. For $k\ge2^{25}$ one has $4\log k\le k/394753$, first at the left endpoint and then by derivatives. Thus the exact iteration in the article satisfies $k^4\theta^k\le1$. Substituting the above $L,M,\alpha$ into the displayed constant in the Lean guide gives a very conservative sufficient bound by the paper argument. The existential threshold in Link.estimate is independent of this explicit paper calculation. The numerical budgets in §6 have their own enclosures. They are far below this sufficient threshold.

