# Line review of 362 and 363

[Text audited](../paper/cutoff134.tex) · [Boundary hypothesis](../paper/optimal133.tex) · [Original enclosure](../computations/cutoff134.py) · [Second computation](../computations/contour135.py)

The conclusions survive for the test as stated. The threshold concerns a common inverse, circular extraction and a specific uniform sufficient inequality. In particular it cannot rule out a different solver with a shorter chain. The all-order explicit constant 192 in Theorem 372 and the asymptotic constant near 4 answer different questions.

## 362

**Lines 4–17.** The domains in §913 are connected, bounded and contain zero. A zero boundary distance is expressly excluded here. Thus there is no remaining exceptional lattice point on the closure besides zero, where the regularized logarithm has a finite harmonic extension. On any segment mentioned in the conclusion the full segment lies in the domain. There is no assertion about integrating through a hole in a non-star-shaped set.

**19–29.** Local uniform sharpness requires one family working for all the indicated points. It does not require one bounded domain containing the entire half-strip. The value at zero is included by continuity.

**31–41.** On the boundary V is at least the log distance, also on the half-strip side by the factor 1/|φ|. Subtracting the harmonic real part of Q preserves superharmonicity. Apply the minimum principle to this difference on the bounded domain. An interior equality would force constancy. In §914 the horizontal strict comparison follows on clearing the positive denominators from 16π−4π²>0 and 2π−4>0. On the vertical side the sufficient comparison is 1/sinh(a/2)<2a/(a²+π²), checked outward. The strictly negative jump prevents constancy across any open side. A disk about a corner contains such a side. A connected domain avoiding the whole boundary and containing zero stays inside.

**46–55.** At the first exit on the positive real ray the nearest lattice point is zero. The strict excess over log distance contradicts the hypothesized constant after taking the interior limit to that boundary point, with no boundary smoothness assumption. Conversely on each conformal level the log gap is exactly −log r. The radial enlargement of any compact subset is compact and contained in the convex half-strip. The exhausting levels therefore work for every associated integral.

## 363

**57–81.** The requirement that the entire closed disk of radius qc be inside D is essential. It excludes the lattice point −2a. The cost is a comparison on the closed disk, with no freedom to pick another weight for each mesh angle. Strict positivity of the exponent is the criterion tested.

**84–120.** At u=q and v=−c the clock modulus is c/(1−exp(−c)). Take logs and multiply by w=qc. The constant log w cancels against the integral of log y because that integral is w log w−w. The remaining term is w log(1−exp(−c)). On the negative radius the first interval has integrand −log|φ(−y)|, decreasing from an integrable singularity. On the second the nearest point is −2a, so the integrand is nonpositive. These signs exclude a second maximum, including the junction at a.

**125–132.** The inverse formula gives w=a−2 asinh(s/(2 exp c−1)), which lies strictly between zero and a. The maximum tends to zero as c decreases to zero since both w log c and w log w do. Differentiating it gives w/(exp c−1), not the derivative of w times the log factor. The vanishing derivative in the endpoint variable cancels that term. Integration gives 2c B.

**133–150.** The positive decreasing derivative of w follows from the two decreasing factors displayed. Its limiting slope is a. Multiplication of w/c by c/(2(exp c−1)) proves strict decrease of g. The identity B′=−F/c then gives both displayed derivatives. The derivative with respect to d equals g at the optimizing d, making the strict increase to the right valid. At d=1 the estimate needs c≤2π. For d between 1 and d* use convexity, since the second derivative is 1/d². The derivative test near the root alone would leave competing exterior maxima unresolved. The outward exterior proof covers that gap.

**151–159.** The compact level is chosen before asymptotic estimates. The radius 1.06 is inside the limiting strip, and strict vertical separation survives on each fixed inner level. The radial monotonicity is with respect to u and uses the derivative of u exp(−Re H(uv)). This step does not optimize arbitrary weights independently at different points.

**164–182.** The linear coefficient of the clock log is 1/2, and the first H coefficient is positive. Chebyshev's elementary inequality |sin(nθ)|≤n|sin θ| gives the second factor n in the angular cost. Integrating Q to obtain H removes one power in the tail estimate. The stated two tail allowances sum to less than the first harmonic. This gives the boundary minimum, then the harmonic minimum principle gives the disk minimum. The value at zero is interpreted by continuity.

**184–200.** For β strictly below B there is positive slack, so first take r sufficiently close to one and then T below ar, retaining slack. The common contour proof needs both choices fixed. In the tail statement j is spatial degree, n the site cutoff and L a fixed comparison degree. The bounded clock and exponential factors give a square root bounded by a constant times √(j/n), while the full test has a fixed strict margin below one. Keep L+1 of the former factors and sum the remaining geometric tail times the polynomial weight. This justifies the constant depending on L and avoids using a fixed small number as a uniform inverse power of n. Ceilings only change the limiting test by a uniform vanishing term. The nested circles must use their smaller admissible radius. The summation ratio stays below one for β near the optimum and d>d*.

**205–238.** With p=1−exp(−c) the derivative has denominator (1+p)√(1−2λp+p²). Two integrations account for two divisions by the Taylor index. The Legendre coefficients have modulus at most one, hence the alternating convolution has bound j+1. The code adds the entire geometric tail including the first omitted term. It checks all 500 closed derivative boxes, endpoint signs, and recursively covers both exterior pieces up to 6.29 using the decreasing B and the larger log denominator at the right end. The coarse unit and very small c tests are separate.

As an independent check I used the unreduced expression 4s/((1+p)√((1+p)²+s²(1−p)²)) for the derivative, expanded with ball series. Its two quadratic roots have unit modulus. On radius .75 the derivative has modulus at most 16a<64. Cauchy bounds both integrated tails from term 90 by 64p(4p/3)^90/(1−4p/3) before normalizing B. A fresh bisection of the critical equation and the two endpoint signs agree with the manuscript. [Output](../computations/contour135.log). This second calculation checks the local numerical bracket. The global exclusion still uses the original outward test.
