# Which comparisons cost the full price of monotonicity?

Consider the half-line experiment in the article. A signal \(f\) has derivative of Lipschitz constant at most one. The data are \(y_j=f(j)+e_j\), \(j\ge0\), with \(|e_j|\le A\), and \(D=2A\). The target is \(I(f)=\int_0^\infty f(t)p(t)\,dt\) for a positive exponential mixture \(p\) of total mass one. Merge equal rates and discard zero amplitudes before counting poles. Risk means worst absolute error over all signals and allowed errors. Recovery rules may be nonlinear.

**Main theorem.** Let \(g_*\) be the unique maximizing signal with samples in \([-1/16,0]\), put \(d_j=-g_*(j)\), and set
\[
 S_D=\{j:d_j>D\},\qquad h_j=(d_j-D)_+ .
\]
The price of global order preservation is already incurred by imposing the single comparison \(R(-h)\le R(h)\). A comparison differing only on a set \(S\) can cost that much if and only if \(S_D\subseteq S\). This identifies the smallest possible set of differing coordinates, including at equality in any depth test. With \(N\) distinct poles,
\[
                         \boxed{|S_D|\le 2(N-1).}
\]
The bound is sharp even at strictly positive noise for each \(N\). Every positive integer \(k\) is realized as the minimum number of required coordinates using exactly \(1+\lceil k/2\rceil\) poles. In particular the restriction to a single differing coordinate cannot be retained for all two-pole banks. The distinction between a single pair and a single differing coordinate matters.

We first prove the price statement. Sections 2 and 3 give the upper count and an explicit construction. Section 4 gives the optimal order in the noise width with absolute error at most eleven. These results use the contact and linear-attainment facts in the earlier supplements on negative weights and local stability. None of the counting proof needs the numerical value of the sharp universal width.

## An arbitrary set of ordered coordinates

For any subset \(S\) of the nonnegative integers, require \(R(y)\le R(z)\) when \(y\le z\) and the sequences agree off \(S\). Define
\[
 V_S(D)=\sup\{ I(g):\operatorname{Lip}(g')\le1,\quad
     g(j)\le0\ \text{for all }j,\quad g(j)\ge-D\ \text{for } j\notin S\}.
\]
Write \(V(D)=V_{\varnothing}(D)\), \(V_\infty=V(1/16)\). All these suprema are attained. The exact minimax price of the restricted order requirement is
\[
                         \boxed{W_S=A+V_S(D).}
\]
Even just one pair differing only on \(S\) attains this price.

**Compactness.** The zero signal is feasible. Write \(\mu=\int t p(t)\,dt>0\), \(m=\int t^2p(t)\,dt\), and choose an integer \(K>\mu+1\). With \(u=g'(0)\), Taylor's bound gives \(I(g)\le g(0)+u\mu+m\) and \(g(0)+uK\le K^2\). For \(I(g)\ge-1\), the first inequality and \(g(0)\le0\) bound negative slopes. For positive slopes combine both inequalities to get \(u(K-\mu)\le1+m+K^2\). These bounds in turn bound \(g(0)\) below. Take a locally convergent subsequence in \(C^1\) and use quadratic domination in the integral. All the sample constraints pass to the limit.

**Lower bound.** Given a maximizing \(g\), let \(h^g_j=(-g(j)-D)_+\). These entries vanish off \(S\). The signals \(\pm(A+g)\) produce observations \(\mp h^g\), since \(|A+g(j)+h^g_j|\le A\). Every rule of risk at most \(W'\) satisfies
\[
 R(-h^g)-R(h^g)\ge 2(A+V_S(D)-W').
\]
This one pair therefore costs at least \(W_S\). When the pair coincides, the inequality gives the ordinary unrestricted lower bound.

**Upper bound.** For data \(y\), consider all signals \(f\) satisfying
\[
 f(j)\le y_j+A\quad\text{everywhere},\qquad f(j)\ge y_j-A\quad(j\notin S).
\]
Use the supremum of \(I(f)-W_S\) over these candidates, including one additional candidate value
\(\min(y_0,y_K)-A-K^2-m+W_S\).
This defines a real number even for impossible data. In fact any signal with \(f(0),f(K)\le B\) has \(I(f)\le B+K^2+m\) by the slope argument above. The additional candidate is at most \(I(F)+W_S\) for a signal \(F\) producing \(y\), by the same bound on \(-F\). Increasing the data only on \(S\) enlarges the candidate set and cannot lower the extra value. The rule is therefore ordered as required.

For possible data \(F\) itself is a candidate. For any candidate signal \(f\), the function \((f-F)/2-A\) is feasible for \(V_S(D)\). Hence \(I(f)-I(F)\le2W_S\), proving the risk guarantee. The rule works on all sequences, without a bounded-difference restriction on the ordered pairs.

## Why the support is exact

On the whole grid the problem with only the upper constraints \(g(j)\le0\) has value \(V_\infty\) and unique maximizing signal \(g_*\). Here is the needed equality argument. Use the physical tap array and kernel at \(1/16\). All taps are nonnegative by the earlier clipping theorem and repricing. They decay exponentially. The first two taps are strictly positive. At zero this follows from strict convexity and a negative point in the first cell. At one, zero tap would give convexity across the positive height between two negative points. For every candidate, including those unbounded below at the integers,
\[
 I(g)=\sum_j\beta_jg(j)+\int_0^\infty K g''\le\int_0^\infty |K|=V_\infty.
\]
Exponential decay and at most quadratic growth justify the integration by parts. Equality forces \(g(0)=g(1)=0\) and \(g''=\operatorname{sgn}K\) almost everywhere, determining \(g\) uniquely.

Consequently \(V_S(D)=V_\infty\) exactly when \(g_*\) satisfies the lower constraints off \(S\). By attainment this is precisely \(S_D\subseteq S\). If a required lag is missing, the preceding envelope has strictly smaller risk while respecting every comparison allowed on \(S\). Conversely, the lower bound with \(g_*\) gives the advertised pair. Thus even choosing a different pair, allowing unbounded histories or adapting the common entries cannot eliminate a required lag.

In particular the smallest number of differing coordinates at width \(D\) is the number of plateau depths strictly greater than \(D\). Below the individual cutoff every unrestricted minimax rule reverses the pair. The statement persists for excess risk less than \(V_\infty-V(D)\). For the optimal linear coefficients it gives
\[
          \sum_{j\in S_D} h_j(-\beta_j(D))\ge V_\infty-V(D).
\]
This is a weighted signed sum. The number of necessary coordinates in the comparison and the number of negative coefficients in an unrestricted optimal filter are different questions.

## The exact constraint on a specified pair

For completeness, let \(y\le z\) both be possible. Write \(Q(y)\) for the largest compatible target. The exact price of \(R(y)\le R(z)\) alone is
\[
 \max\{A+V(D),\ (Q(y)+Q(-z))/2\}.
\]
Indeed at error \(W'\ge A+V(D)\) the allowed interval at data \(v\) is \([Q(v)-W',W'-Q(-v)]\). Its endpoints come from attainable extrema by local compactness and quadratic domination. For distinct observations choose the lower endpoint at \(y\) and the upper endpoint at \(z\), keeping an unrestricted minimax rule elsewhere. If the observations coincide, the extra condition is automatic.

Suppose \(V(D)<V_\infty\). A pair incurs full price precisely when there is an affine function \(a\) for which both
\[
 |y_j-a(j)-(A+g_*(j))|\le A,\qquad
 |z_j-a(j)+(A+g_*(j))|\le A
\]
hold at every knot. Indeed for the upper compatible extremizer at \(y\) and the lower one at \(z\), their half-difference minus \(A\) has nonpositive samples. Full price requires equality in the preceding kernel argument. Since \(|g_*''|=1\) almost everywhere, their midpoint is affine. The converse follows by inserting the displayed pair of signals. In particular \(z_j-y_j\ge 2h_j\) whenever \(h_j>0\). The pair \(-h,h\) simultaneously minimizes every coordinate gap.
