# Conditional refinement for the first unresolved coefficient

**Research note · 29 December 2026 · Separate from the short filtering article**

Theorem 387 of the [long preprint](https://github.com/Refacte/periodic-filtering/releases/tag/v4.0.0) uses a common ordinary price at every node of the 489-point circle. Keeping one angular term and the local scale of the cubic remainder gives a smaller sufficient replacement set. No position has been recomputed. The old positions are still insufficient to sign the coefficient. This note does not claim positivity, onset, or a reduction in the required number of samples for the full series.

## Statement

Retain all hypotheses of §1009, including the certification assumptions of §§887, 930, 938 and 963, the original chart and branch, the order-2351 circle and radius $a=59/10^7$. Require the time coordinate with $|y|\le3$, $|\sigma|<2$ and the common fixed-segment estimates of §§626, 655 and 705–706 throughout the regular comparison. Keep the raw measurement conventions of the release. Replace 159 representatives in the order printed by [angular.log](angular.log) using certified positions on the same branch at the same nodes. Suppose their **aggregate weighted measurement price** is at most .01 in the units of $G_{370}$ and the **new** nominal center before gauge is at least 6.64. Then the conclusions $X_{371}>0$ and $w_{370}>-1$ of §1009 follow, under the same prediction assumptions. No subset of 158 suffices at that threshold with the specific additive caps below, even if the replacements are free of error. This is a statement about these caps. Tighter error analysis or a larger recomputed center could change the count.

## Angular control of the moving scale

Use $J=2450$, $M=21000$, $\epsilon=a\exp(2\pi i l/489)$, $h=-\log(1-\epsilon)$ and $E(z)=(e^z-1)/z$ extended at zero. The time equation is $v=j+y+\sigma\log(vE(-hv))$, with $s^2=1/(vE(hv))$. Use the branch continued from positive real time. On the disk $|v-j|\le32$ we have $|hv|<.13$. There $|E(-hv)-1|<.07$ by the absolute series and $|\log(vE(-hv))|\le\log j-\log(1-32/j)-\log(.93)<10.1$. This maps strictly into the disk with derivative bounded by $2(1/(j-32)+6\cdot10^{-6}\exp(.13)/.93)<.001$. The bound on $\sigma$ is consistent with the release gauge calculation on .01. Thus the designated solution stays in this disk. Also
\[
 |hv-j\epsilon|\le (32+Ma)a/(1-a)<.000192 .
\]
For $c_l$ the integer lower rounding in [prices.csv](prices.csv), $c_l/10^6\le\cos(2\pi l/489)$. The columns are representative, scaled cosine, and integer ordinary price, without a header. Write $t_j=6\cdot10^{-6}(j+32)$. Since $\sum_{m\ge2}.13^{m-2}/(m+1)!<1/5$ by geometric comparison, we get
\[
 \Re E(hv)\ge g_j=1+(ja c_l/10^6-.000192)/2-t_j^2/5,
 \qquad |s|^2\le b_j=1/((j-32)g_j).
\]
The executable verifies $g_j>0$ and $b_j<.0205^2$ everywhere. Use the conjugate bound at the opposite angle.

## Entrywise comparison

Split the error along the same averaged system into the ordinary forcing and the other contributions. This split is linear **after** fixing the segment. Bounds on the segment continue to use the original coarse argument. Keep the terminal and fold prices unchanged. The new argument works only on the ordinary part, with zero terminal error for that part. Keep $x=.02a+4\cdot10^{-11}$, $h_0=.013a+.0001/J$, $y_0=x+2.23h_0$, $d=1.24a$ in the release's NativeReview125 estimates. These are the same small-radius bounds at a smaller mesh. The quadratic term is
\[
 L=(4.4+41.4\cdot1.002)d^2/(2(.05-d)).
\]
Substitution gives $1.1(20.9d+22.5x)<.0002$ and
\[
 \{\,.48d+1.1(L+22.5\cdot1.002x+4.6y_0+1.4h_0)\,\}/.99
 <\delta=8.66\cdot10^{-6}.
\]
In the upper left critical transfer entry the constant is one and the linear coefficient vanishes by the moving-frame identity. The quadratic coefficient has absolute value below 1.50001. The absolute terms of degree at least three, divided by $.0205^2$ at radius .0205, sum to less than .025 using 32 Taylor terms and the disk-.2 bound $10^{16}$. At a smaller radius $r$ that last bound after division by $r^2$ gains a factor $r/.0205$. This uses the geometric tail too. All other critical bounds are as in §§705–706.

With $r_j$ rounded up from $\sqrt{b_j}$, propagate from $v_M=w_M=0$ using
\[
 \binom{v_j}{w_j}=1.087\binom11+
 \begin{pmatrix}
 1+(1.50001+.025r_j/.0205)b_j+\delta & .722b_j+\delta\\
 .0035+\delta & .023+\delta
 \end{pmatrix}\binom{v_{j+1}}{w_{j+1}} .
\]
Here $v_j$ denotes the error bound, distinct from the time coordinate above. The current inverse contributes at most $1.086/.9998<1.087$. All entries are nonnegative upper bounds. At J the computed upper pair satisfies $100w_J\le v_J$ and $v_J<294000$. The two frame matrices have entry bounds $(1.347,10^{-90},10^{-90},1.001)$ and $(.148,.502,10^{-90},10^{-90})$ in row order, checked by the release's native125 critical pass. Acting on the upper pair costs at most $1.351v_J$ in either row. With $t=2048a$ the local polynomial costs at most $2.86+.01t+3000t^2<3.30$, and the projected row at most $58733+29268t<59087$. Allow one extra unit for the inverse defect and projected remainder as in NativeReview125. This yields the ordinary coefficient
\[
 C_l=\left\lceil77000000\cdot3.30+59087\cdot1.351\,v_J+1\right\rceil .
\]
The prices use the specified upward rounding in the program, with state unit $10^{-24}$. The independent transpose program sums forward dual weights and bounds the effect of every backward rounding. Even the lower and upper adjoint ceilings agree at all 245 nodes.

## Budget and checks

Use the nodal price $C_l R_l+11500000 T_l+4F_l$ in place of the old one. The raw record bounds are taken unaltered, weighted once at zero and twice elsewhere. Multiply their sum by $W_{370}a^{-370}/489$ as in §1009. The ordinary coefficients range from 20,481,600,224 to 22,968,735,549. The unrefined charge decreases from about 27.99525 to 25.38719. Sorting in decreasing order of weighted price minimizes the retained sum for every cardinality. With 159 replacements the retained charge is below 6.55535. With 158 it is above 6.64605. Keeping all other charges from §1009 gives
\[
 G_{370}>6.64-6.55535-.01-.013=.06165>.047\cdot1.000001\cdot349/373.
\]
Apply §999. Even perfect replacements cannot overcome the 158-case retained sum at the stipulated floor using these caps alone. At center floors 6.54 and 6.74 the corresponding sufficient counts are 160 and 158. The old center cannot substitute for a recomputed one.

Use the unmodified source package of public v4.0.0, Python 3.12 and python-flint 0.9.0. The first program checks the manifest digest, relevant code and circle data before loading the release. With the current directory here and the expanded source at version4, run

~~~sh
python -B angular.py version4/computations
python -B transpose.py
~~~

The second program needs only the supplied price table and python-flint. It checks arithmetic on the same rounded matrices by a separate traversal. Neither program proves the analytic hypotheses, validates new measurements or reads the unrelated high-degree pilot. Keep these conditions explicit in any continuation.
