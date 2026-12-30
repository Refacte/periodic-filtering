# Effective exhaustion on the integer grid

Let \(p\) be continuous, integrable and positive on the open positive half-line, with a continuous extension to zero. For \(D\ge0\) take differentiable signals whose derivative has Lipschitz constant at most one and whose integer samples are in \([-D,0]\). Write \(V_D(p)\) for the supremum of \(\int_0^\infty fp\), \(C_D(p;N)\) for the finite maximum on \([0,N]\), and \(T_m=\int_m^\infty p\). All finite records in this supplement include both endpoints.

**Uniform error.** For every integer \(N\ge1\),
\[
 |C_D(p;N)-V_D(p)|\le T_N/8 .
\]
The estimate has no dependence on the width. On each unit cell the signal differs from its linear interpolant by at most \(v(1-v)/2\) at local coordinate \(v\), by convexity after addition or subtraction of a quadratic. Thus \(f\le1/8\), proving one side by restriction.

For the reverse inequality, choose a finite maximizer from integer-grid duality. The last two samples vanish. Indeed the endpoint vanishes and a depressed sample needs two interior neighboring contacts, excluding \(N-1\). At \(N=1\) use the two endpoints. Extend the last cell by odd reflection about \(N\), then repeat at each successive integer. In the rule \(f(c+t)=-f(c-t)\) the two derivatives agree at \(c\), and the new far endpoint has value zero. The derivative keeps Lipschitz constant one across a join by the triangle inequality. Every compact interval meets only finitely many joins. All added samples are zero, so that the added signal stays above \(-1/8\). This proves the claim. Left extension by the tangent at zero identifies the one-sided class with restrictions of global differentiable signals having the same derivative constraint.

**Tapered exhaustion.** Suppose \(q=p\) up to an integer \(m\le N\), \(0\le q\le p\) through \(N\), with the finite continuity and strict interior positivity hypotheses. Then
\[
 -T_m/8\ \le\ C_D(q;N)-V_D(p)\
 \le\big(\min(D,1/16)+1/8\big)T_m .
\]
For the lower bound restrict any half-line signal and discard the missing density against \(f\le1/8\). For the upper bound reflect a maximizing finite signal clipped to \(1/16\), using the preceding proof. Against the missing density it is bounded below by \(-\min(D,1/16)-1/8\). The same argument works with any smaller proved clipping width. In particular \(m=4k,N=5k\) transfers every common tapered value identity to the half-line by uniqueness of limits. This argument needs no claim about existence of a half-line maximizer. For an exponential mixture \(p=\sum_i c_i\lambda_i e^{-\lambda_i x}\) the tail is \(\sum_i c_i e^{-\lambda_i m}\).

**The half-line comparator.** For the normalized bank, take the kernel infimum over summable heights \(x\) with \(x_0=0\). The finite dual gives an independent route to the same limit. Cut after \(n+1=N\) and set the last height to zero. The changed cell norm costs at most \(|x_{n+1}|\), the previous tap at most \(D|x_{n+1}|\) extra, and the endpoint costs at most \(D|x_n|\) because the one-sided hat has nonnegative mass. Dropping the nonnegative remaining costs yields
\[
 C_D(p;n+1)\le J_D(x)+(1+D)|x_{n+1}|+D|x_n| .
\]
Conversely pad finite minimizing heights with zeros. The last tap gains the outgoing nonnegative half-hat mass, so the negative part cannot increase. The only extra cost is bounded by the zero-height kernel tail, which is at most \(T_N/8\) by integrating the cell Green function. Passing to limits first for each fixed summable trial and then taking its infimum identifies the infimum with \(V_D\). No infinite optimal kernel is assumed.

**From values to errors.** Let \(\sum_i c_i=1\), \(c_i\ge0\), \(\lambda_i>0\), and let each observation have independent adversarial error bounded by \(A\). Write \(D=2A\). The least uniform error among all maps on the full sample sequence is \(A+V_D\). For a strip-feasible \(g\), the signals \(\pm(g+A)\) can both give the zero observations. Conversely half the difference of any two compatible signals, shifted down by \(A\), is strip-feasible. The output diameter is at most \(2(A+V_D)\). On a nonempty fiber use the supremum minus \(A+V_D\). Use any output on the empty fibers.

For the assembled coefficients the absolute worst-case error is attained. Summability and the vanishing boundary term follow from the finite prefix, exponential tail and at most quadratic growth of signals. Integration by parts gives the kernel term and the noise charge. A second primitive of the cellwise kernel sign has derivative Lipschitz constant at most one, and the noise signs can be chosen to add to the curvature contribution. Thus the shifted risk is exactly the smooth cost plus \(D\) times the total negative tap mass. The two identifications put the article's quartic estimate in the original observation model.

**Formal scope.** The accompanying Lean sources prove the integer-grid exhaustion, the normalized bank comparison in Theorem 4 and the sharp offset statements. The later sections use the sharp clipping supplement for finite contacts and notation. They combine written proofs, selected formal scalar lemmas and rational arithmetic checks. Their complete analytic proofs are outside the present Lean package.
