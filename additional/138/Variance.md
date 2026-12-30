# Summing the remainder in Lemma 5

[Variance.lean](../../article/lean-risk/Variance.lean) imports [Taper.lean](../../article/lean-risk/Taper.lean). Its 15 theorem declarations are in the namespace Periodic.Variance. This module proves the summation step of Lemma 5 of the short article. The proof works for any finite positive-rate subbank, even when the rate scales are very close. The empty subbank and zero-amplitude terms are allowed.

For each pole let $a_i=c_i\lambda_i\ge0$ and $\lambda_i>0$. In the code the arrays are a and l. Set
\[
 p_{ij}=a_i\exp(-\lambda_i j),\qquad
 A_j=w_j\sum_i p_{ij},\qquad
 T_j=w_j\sum_i p_{ij}(\lambda_i+u_j)^2,\qquad
 S=\sum_i\frac{a_i}{\exp(\lambda_i)-1}.
\]
Here $u_j=1/d_j$ on the cells of interest. In this file the letter u denotes the reciprocal width, independently of its use for a logarithmic derivative elsewhere in the article. The definitions A, T and loss implement these expressions and the quotient $T_j^2/A_j$. At $A_j=0$ the quotient is interpreted as zero.

## The checked estimate

For every integer $k\ge2$, assume $0\le w_j\le1$ and $w_j u_j^4\le35/k^4$ at $j\ge k$. The theorem total proves convergence and
\[
 \sum_{j\ge k}\frac{T_j^2}{A_j}\le\frac{3352 S}{k^4}.
\]
No sign assumption on the reciprocal-width array is needed for this estimate. The nonnegative terms can be restricted to regular sites, or one can set the weight to zero elsewhere. The bound is explicit and has no dependence on separation of the rates or their number.

* **variance, comparison.** Apply the nonnegative weighted variance identity with weights $w_jp_{ij}$ and values $(\lambda_i+u_j)^2$. The quotient is at most $\sum_i w_jp_{ij}(\lambda_i+u_j)^4$.
* **fourth, discount, weighted_discount.** The elementary quartic estimate $(x+y)^4\le8(x^4+y^4)$ follows by factoring the difference as $(x-y)^2((x-y)^2+6(x+y)^2)$. The exponential series gives $\exp(\lambda(k-1))\ge(\lambda k/2)^4/24$ since $k\ge2$. Consequently $\exp(-\lambda(k-1))\lambda^4\le384/k^4$. Keeping the weight on the $u_j^4$ term gives $8(384+35)=3352$.
* **term, total.** For $j=n+k$, extract the factor $\exp(-\lambda(k-1))$ and sum the remaining $a\exp(-\lambda(n+1))$ by Taper.gram_sum. A summable majorant and finite interchange give the claimed estimate, including convergence.
* **first, small, terminal.** The weighted Cauchy–Schwarz argument controls the square of the corresponding linear expression by $A_jT_j$ at positive sites. For nonnegative $u_j$ and rates at most $\alpha$ one has $T_j\le A_j(\alpha+u_j)^2$. Also $\sum_i p_{iN}\le S$ at every positive integer N.
* **reflect, recent_eq, cutoff_price.** On the full real line the clamped polynomial satisfies $1-F(x)=F(1-x)$. The actual prefix weight is $1-F((j-4k)/k)=F(d_j/k)$, with $d_j=\min(k,(5k-j)_+)$. The fourth-order zero gives the hypothesis on $w_j u_j^4$. At and beyond $5k$ the weight and the totalized reciprocal are both zero.
* **finite_bank, full_bank.** Apply the general estimate to the exact prefix and the full grid $w_j=1$, $u_j=1/k$. These specializations supply the final two summation bounds without a numerical cutoff or an assumption on neglected poles.

The constant 3352 bounds this one remainder sum. It is not an explicit constant for Theorem 4 as a whole. The analytic work leading to the local comparison, such as the actual two-switch cell integral and derivative estimates, is separate from this calculation. The formal proof here treats the exponential arrays, the cutoff and the infinite sums directly.
