# Two lower bounds with fixed recurrence degree

This module accompanies the section *Sharpness at fixed recurrence degree* of Henry Shin's filtering article. It formalizes the algebraic obstruction for each family, the transfer of the recurrence to the kernel heights, and some steps combining the local estimates. The source is [SharpLower.lean](SharpLower.lean), namespace `Periodic.Sharpness`.

## Scope

The index $k$ counts shifts by $B$. In one residue the sequence $a(k)$ satisfies `Recurs d a` if it admits a nonzero polynomial annihilator of degree at most $d$ at every nonnegative shift. Its coefficients may depend on the problem and on $B$. A leading coefficient other than one is allowed. The analyzed residues start beyond the free prefix.

| Part of the proof | Declarations | Formal conclusions |
|---|---|---|
| Rank and uniform separation | `kernel_iff`, `gap`, `pad` | A compact continuous family of invertible Hankel matrices has a fixed positive entrywise distance from every singular recurrence block. A smaller annihilator can be padded by shifts. |
| Three phases | `anti`, `periodic_gap`, `mu_falls`, `three_phase` | For each $d$ a single $\delta>0$ works for all $5/4\le s\le3/2$ and all degree-at-most-$d$ recurrences. At least one of slots $0$ through $2d$ differs from the specified auxiliary profile by at least $\delta$. Apply this to the normalized tap divided by $h$. |
| Cauchy matrices | `cauchy`, `noKernel`, `integer_gap` | The rational profile $-(xr^k)^3/(1536(1/2+xr^k))$ has a uniform entrywise gap on any compact positive interval of $x$, for $0<r<1$. The elimination proof works over an arbitrary finite index set with positive, distinct row and column parameters in their respective lists. |
| Passing the recurrence through the future sum | `raise_lead`, `raise_eval`, `add_mode`, `scale_mode`, `future`, `future_gap` | A common annihilator for all columns $A(i,k)$ passes to the absolutely summable weighted row sums $\sum_{k\ge0}k A(i,k)$. Scaling and adding the modes $r^i,(r^2)^i$ increase the allowed degree by at most two. The same positive obstruction then applies to some slot between $0$ and $2(d+2)$. For the article use $A(i,k)=\alpha_{j+iB+k}$, $r=e^{-1}$ and $x\in[e^{-2},e^{-1}]$. The constants multiplying the three terms are arbitrary. |
| Counting and scaling | `sum_witnesses`, `additive` | One witness per residue gives a lower bound on the total squared loss, provided the index band contains the relevant shifts. With absolute suboptimality $e$, height scale $\tau$, and $m\ge1/h$, a lower bound $m(\gamma\tau)^2$ and upper bound $C(e/h+\tau^2)$ imply $e\ge \gamma^2\tau^2/(2C)$ for sufficiently small $h$. For three phases the count constant can be absorbed into $\gamma$ by using $m=B$ and scaling the squared bound down by the fixed sampling fraction. Here $e$ is the unscaled gap $H-R$, while the article's local lemma denotes $(H-R)/h$ by $e$. |
| Local identities | `division`, `stationary`, `matching`, `contact` | The rational division, cancellation in the two-cell expansion, four first-order endpoint matches in two equalities, and the exact auxiliary complementarity identity. |

The antidiagonal induction adapts the earlier `Filter83.Degree83.antiKernel` proof. The supplied verifier checks 22 statements in this module, including that adaptation.

The remaining paper arguments include reconstruction and risk, analytic control of the reference and the switches, the localization and replacement inequality, and applying the abstract bounds to the actual residues and cost. The build establishes the listed results over real numbers. It does not verify the whole sharp-order theorem or implementation roundoff.

## Replay

Use Elan, the supplied toolchain Lean 4.30.0-rc2, the pinned Mathlib revision in [lakefile.toml](lakefile.toml), and Python 3.10 or later. From this directory, first obtain the dependencies if necessary and then run the checker with assertions enabled.

~~~sh
lake update
lake exe cache get
lake env python -B verify.py
~~~

With matching precompiled libraries already on `LEAN_PATH`, run `python -B verify.py` directly. The recorded replay used that configuration. The verifier recompiles in a fresh directory, treats warnings as errors, checks each declaration and its transitive axiom report against the [log](Checks.log), and uses the installed Lean checker's replay mechanism. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. Replay trusts the toolchain and imports.
