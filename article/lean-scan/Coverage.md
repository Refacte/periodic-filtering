# Correspondence with the mathematical statements

All new declarations are in `Periodic.Corridor`. The supporting result `Filter136.Taut.optimal` proves optimality given the contact conditions. This addendum supplies existence, uniqueness and the signed recurrence comparison. Each link below opens the file containing the corresponding Lean statements.

## Finite optimization

Step i in Lean runs from vertex i to vertex i+1. Its data rᵢ, qᵢ, ηᵢ and bᵢ correspond to step i+1 of the paper. The functions called `gainAt`, `total` and `width` give

$$
p_j=\prod_{i<j}r_i,\qquad S_j=\sum_{i<j}b_i,\qquad t_i=p_{i+1}^{-2}-p_i^{-2}.
$$

The state starts at z and follows $z_{i+1}=r_i z_i+q_i+\eta_i$. The real initial value and predictions are fixed but arbitrary. `Admissible` means that every nonempty interval $[u,v)$ through n satisfies

$$
\sum_{i=u}^{v-1}\frac{\max(-\eta_i,0)^2}{1-r_i^2}\le B+\sum_{i=u}^{v-1}b_i.
$$

Throughout this section assume $1\le m\le n$, $B\ge0$, $0<r_i<1$ and $b_i\ge0$ for $0\le i<n$. Zero budget and zero increments are allowed.

| Manuscript | Lean declarations | Scope |
|---|---|---|
| Theorem 377, §§984–985 | [existence, compare, unique](Corridor.lean), [two_walls](Endpoint.lean) | Complete finite statement. No monotonicity assumption on the rates. |
| Theorem 375, §981 | [falling_of_rates, suffix_le, exact_suffix](Suffix.lean) | The two constrained problems attain the same minimum when $b_i/t_i$ is nonincreasing through the chosen endpoint. The work bound and moving index remain outside this proof. |
| Theorem 378, §§985–987 | [worst](Suffix.lean) | One endpoint and one admissible path jointly attain the worst signed state for every positive n. The online scan, time and storage bounds remain open in this formalization. |

For Theorem 377, `Polygon` requires the endpoints $Y_0=0$, $Y_m=S_m+B$, the walls $S_i\le Y_i\le S_i+B$, nonnegative increments and the two bend rules. A strict rise of slopes requires upper contact and a strict fall requires lower contact. Lean minimizes the auxiliary energy $\sum (Y_{i+1}-Y_i)^2/t_i$ on the compact box with fixed endpoints. Single-coordinate perturbations give both bend rules. Nonnegative slopes follow from the monotone lower wall. A positive gap between two contact polygons would continue strictly to the right, contrary to their common endpoint.

The signed minimizing path has $\eta_i=-\sqrt{(1-r_i^2)(Y_{i+1}-Y_i)}$ before m and zero thereafter. The theorem proves admissibility through n and the value

$$
\bar z_m-p_m\sum_{i<m}\sqrt{t_i(Y_{i+1}-Y_i)}
$$

where $\bar z_m$ is the state with zero error. Uniqueness concerns the polygon on vertices 0 through m. Different endpoints can use different paths.

For Theorem 375, `Suffix` restricts only the intervals ending at m. Decreasing rates rule out upward bends. The argument keeps the original lower wall before m, changes its last ordinate to zero and widens the budget to $S_m+B$. This permits the variational comparison with every suffix-feasible competitor. The path given by `two_walls` already satisfies the stronger interval conditions and hence each suffix condition.

## Coherent forecasts

[Coherent.lean](Coherent.lean) treats the exact representation and test in §1001. It supplies a two-sided estimate for the coherent case of Theorem 383 and a sign implication under explicit numerical hypotheses. It does not require an infinite-order argument.

* `closed_form` works for arbitrary sequences r and g. With $w_0=5.7809$ and predictions $(g_{i+1}-1)-r_i(g_i-1)$, it proves $1+w_m=g_m-p_m(g_0-6.7809)$ at every natural m. The same g is reused at each shared vertex.
* `interval_trigger` assumes $p_m\ge0$, $C\le g_m$, $g_0\le D$ and $p_m(D-6.7809)\le C$. It concludes $w_m\ge-1$.
* `head_room`, `ratio_bounds` and `tol_bound` establish the initial margins, gain bounds and propagated tolerance used by `paired` and `conditional_sign`.

Let $h\in\{370,371\}$, $k_j=h-2+2j$, $r_i=(h+2i-21)/(h+2i+3)$ and $u_j=G_{k_j}/c$. The last identification describes the intended application. Lean accepts arbitrary u satisfying the following hypotheses. The predicate `HeadBox` assumes $1\le c\le1.000001$ and the stated bounds on

$$
H=10^8(h-3)(h-4)c u_0/(226\cdot227).
$$

| h | Lower H | Upper H | L | U |
|---|---:|---:|---:|---:|
| 370 | 1787581352 | 1787581622 | 0.0464556 | 0.0464636 |
| 371 | 1785127055 | 1786771036 | 0.00002765 | 0.0062793 |

Under `HeadBox` and $|g_j-u_j|\le3^{-k_j}$ at just $j=0,m$, `paired` proves

$$
L p_m < u_m-1-w_m < U p_m.
$$

With the additional bounds C, D and the weak trigger inequality above, `conditional_sign` proves $u_m>0$. Even equality in the trigger suffices. Intermediate observation errors cancel exactly. Independent recomputation of a shared observation can break this identity.

The initial intervals, the identification of u with the physical scores, and the endpoint accuracy requirements are hypotheses. Establishing them for a physical solver, verifying the trigger on the required range and deriving permanent sign onset remain separate tasks.
