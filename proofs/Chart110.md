# A corrected finite chart at the equilibrium and two-cycle

The purpose of this construction is to divide the slow correction by the generator of the shift as an identity of holomorphic germs. Dividing only away from the small cycle would give estimates depending on the distance to that cycle.

## 1. Statement

Use the unscaled width excess and center, and the exact normalization of [Regular105](Regular105.md). Write \(H_h\) for the local backward step,
\[
 \mathcal C_h(H_h(W))+\mathcal B_h(W)=0,\qquad H_h(0)=0.
\]
It is holomorphic in both arguments at the equilibrium since \(C_h(0)=\mathcal C_h'(0)\) is invertible. Use \(r(h)=e^{-4\alpha(h)}\), \(r_0=r(0)\) and
\[
 V(\xi)=-\frac{\xi(h+\xi^2)}{2(1-\sigma(h)\xi^2)},\qquad
 \partial_d\Phi_d(\xi)=V(\Phi_d(\xi)),\quad \Phi_0(\xi)=\xi,
 \qquad X(\xi)=-\Phi_1(\xi).
\]
We suppress \(h\) on the right. The flow exists near zero for bounded complex times on restricting the state and mesh disks. It is odd, \(X\Phi_d=\Phi_d X\), and
\[
 V(\Phi_d(\xi))=\Phi_d'(\xi)V(\xi),\qquad V(X(\xi))=X'(\xi)V(\xi).
\]
A prime on a flow map means derivative in the input. For \(u=\xi^{-2}\) one has \(du/dd=(1+hu)/(1-\sigma/u)\). Integrating over a unit shift gives the near-one quotient in [Chart102](Chart102.md), equation (2), so this is the same signed step. For example with \(w=u(1)/u(0)\), the ratio of \(1+hu\) is \(\exp(h(1+\sigma\log w)/(1+h\sigma))\). The germ identity extends through exceptional factors by holomorphy.

Fix any integer \(K\ge4\). There are holomorphic vector germs \(\varphi(\xi,h)\) and \(e(\xi,h)\), real on real arguments, with \(\varphi\) agreeing through degree \(K\) in \(\xi\) with the exact formal chart of [Identity-review105](Identity-review105.md), Part IV. For
\[
 T(\xi,d,b)=\varphi(z)+e(z)V(z)b,\qquad z=\Phi_d(\xi),
\]
define the pullback of a step by
\[
 H_h(T(X(\xi),d,b))=T\big(\xi,d+g(\xi,h,d,b),r_0 b+l(\xi,h,d,b)\big).
\]
Then the corrections \(g,l\) are holomorphic near the joint origin. More precisely, with bounded holomorphic coefficients on smaller fixed polydisks,
\[
 \begin{aligned}
 g&=V(\xi)\{\xi^{K-1}g_0+b g_1+b^2 g_2\},\\
 l&=\big(r(h)X'(z)^2-r_0\big)b
       +V(\xi)\{\xi^{K-1}l_0+b l_1+b^2 l_2\}.                  \tag{1}
 \end{aligned}
\]
In particular \(r(h)X'(z)^2-r_0=O(|h|+|\xi|^2)\), even at nonzero \(d\), since \(X\) is odd with \(X'(0)=-e^{-h/2}\), and \(\Phi_d(\xi)=O(\xi)\). The difference \(X'(z)^2-X'(\xi)^2\) is itself divisible by \(dV(\xi)\). At \(b=0\) both corrections are divisible by \(\xi^{K-1} V(\xi)\). The apparently degenerate state chart \(T\) at the roots of \(V\) is used through these holomorphic identities, without asserting invertibility of \(T\) in its last two variables at a root.

## 2. Matching both the value and first derivative of the chart

Write \(q^2=-h\). Let \(\mathcal F(\xi,h)=\sum_{j\ge1} f_j(h)\xi^j\) be the exact formal chart. Its coefficient germs obey the functional equation
\[
 H_h\big(\mathcal F(X(\xi),h)\big)=\mathcal F(\xi,h).
\]
We can evaluate a formal derivative in \(\xi\) and then substitute \((\xi,h)=(q,-q^2)\) in formal power series, since every given output order uses finitely many coefficients. The variable \(q\) is a local parameter on the cycle, unrelated to the determinant coefficient denoted by the same letter in Cycle104.

The exchanged states \(\mathcal F(\pm q,-q^2)\) are the Taylor series of an analytic pair \(p(q),p(-q)\). Indeed the first rows at these formal values give opposite width excesses \(w,-w\) and the same \(d_0=(1+w)(\chi-t_+)=(1-w)(\chi-t_-)\). Since \(w/q\) has nonzero constant by the linear chart, division of the odd residual by \(w\) is legitimate in the formal identity. The regular equations \(E(w^2,d_0)=O(w^2,d_0)=0\) of [Cycle104](Cycle104.md), Part 1, have unique formal solutions given by the analytic implicit function theorem. Take the square root with \(w/q\) equal at zero to the linear width coefficient. This proves the claim without convergence of the double series.

The derivatives require one more choice since the overall scale along a cycle is free. Write
\[
 B(q)=X'(q)\,D H_{-q^2}(p(-q)),\qquad
 J(q)=\partial_\xi\mathcal F(q,-q^2).
\]
Here the derivative defining \(J\) is at fixed mesh. One has the formal identity \(J(q)=B(q)J(-q)\). The product \(B(q)B(-q)\) has the simple eigenvalue one identically. In fact \(X'(\pm q)=-\exp(h/(1+h\sigma))\), and the simple slow eigenvalue of the **backward** two-step derivative is \(1/M(h)=\exp(-2h/(1+h\sigma))\) by Theorem 96 and the exact gauge. Equivalently the formal eigenvector with nonzero constant proves the vanishing Taylor series of the analytic characteristic determinant at one. The other eigenvalue at \(q=0\) is \(r_0^2<1\).

Choose an analytic eigenvector \(j(q)\) of this product at one by projecting \(J(0)\) onto its simple eigenspace, so \(j(0)=J(0)\). Set
\[
 w_1(q)=\tfrac12\big(j(q)+B(q)j(-q)\big).
\]
It satisfies \(w_1(q)=B(q)w_1(-q)\) and \(w_1(0)=J(0)\), because \(B(0)J(0)=J(0)\). The formal vector \(J(q)\) is \(a(q)w_1(q)\) for a formal **even** scalar unit \(a\). Indeed the formal kernel is free of rank one by the simple eigenvalue, and substitution into the one-step identity gives evenness. For \(L=K+4\) replace \(a\) by its Taylor polynomial through degree \(L\). The resulting analytic vector \(j_*(q)\) satisfies the exact same one-step identity and agrees with \(J\) up to error \(O(q^{L+1})\) in jets.

Let \(f_{\le L}=\sum_{i=1}^L f_i(h)\xi^i\). Define
\[
 \varphi(\xi,h)=f_{\le L}(\xi,h)+\sum_{i=K+1}^{K+4} A_i(h)\xi^i .
\]
Impose \(\varphi(\pm q,-q^2)=p(\pm q)\) and \(\varphi'(\pm q,-q^2)=j_*(\pm q)\). To solve for \(q^i A_i(-q^2)\) use the variable \(u=\xi/q\) and the value and \(u\)-derivative conditions at \(u=\pm1\). The constant four-by-four matrix is invertible because a polynomial \(u^{K+1}P_3(u)\) with \(\deg P_3\le3\) and double zeros at both points vanishes. The errors of the initial polynomial are \(O(q^{L+1})\) in values and in \(u\)-derivatives, the latter including the factor \(q\). Thus each new coefficient after division by \(q^i\) is analytic. Uniqueness of the interpolation under \(q\mapsto-q\), \(u\mapsto-u\) gives evenness of the divided coefficients and hence holomorphy in \(h\). All choices preserve reality.

The resulting defect
\[
 R(\xi,h)=H_h(\varphi(X(\xi),h))-\varphi(\xi,h)
\]
is divisible by \(\xi^{K+1}\) by the retained chart equations. Both \(R\) and \(R_\xi\) vanish at \((q,-q^2)\) by construction. Consequently \(R=\xi^{K+1}(h+\xi^2)^2 R_1\) for an analytic vector \(R_1\). To see the double factor write \(R=\xi^{K+1}R_2\), divide \(R_2\) first by \(h+\xi^2\) in the coordinates \((\xi,h+\xi^2)\), then use the derivative condition away from \(\xi=0\) to obtain the second division by continuity. In particular
\[
                         R\in \xi^{K-1}V(\xi)^2\,\mathbb C\{\xi,h\}^2 .       \tag{2}
\]

## 3. Aligning and normalizing the fast column

For \(\xi,h\) near zero take \(e(\xi,h)\) in the analytic eigenline of
\(D(H_h\circ H_h)(\varphi(\xi,h))\) whose eigenvalue at the origin is \(r_0^2\). This eigenline is separated from the slow one there. Normalize by
\[
 \det C_h(\varphi(\xi,h))\ \det[\varphi'(\xi,h),e(\xi,h)]=1.
\]
This is possible since \(\varphi'(0,0)\) is a nonzero slow eigenvector. At a root of \(V\), the states \(\varphi(X)\) and \(\varphi(\xi)\) lie on the equilibrium or on the exact cycle. Hence \(D H_h(\varphi(X))\) carries the fast eigenline there to the fast eigenline at \(\varphi(\xi)\), by the chain rule and invertibility. It carries the tangent \(\varphi'(X)\) to \(\varphi'(\xi)/X'(\xi)\), by (2). Its determinant by the two-block identity of Cycle104 is
\[
          r(h)\,\frac{\det C_h(\varphi(X))}{\det C_h(\varphi(\xi))}.
\]
Taking the determinant of the images of the two columns now gives
\[
        D H_h(\varphi(X))e(X)=r(h)X'(\xi)e(\xi)
                              \qquad(V(\xi)=0).
\]
Therefore the difference of the two sides is divisible by \(V(\xi)\) as an analytic germ. The two necessary distinct factors are \(\xi\) and \(h+\xi^2\). One can divide first by \(\xi\), then restrict to \(h=-\xi^2\) and extend through the origin before the second division.

## 4. Pullback of a delayed correction

At \(z=\Phi_d(\xi)\), put \(a=g\), \(\tilde b=r_0 b+l\). Subtract \(\varphi(z)\) on both sides of the desired identity and divide by \(V(z)\). On the current side we obtain the analytic function
\[
 \frac{\varphi(\Phi_a z)-\varphi(z)}{V(z)}
       + e(\Phi_a z)\,\Phi_a'(z)\tilde b .
\]
The quotient is analytic by integrating \(\varphi'(\Phi_s z)\Phi_s'(z)\) from \(s=0\) to \(s=a\). At \(a=0\) the expression equals \(e(z)\tilde b\) for every small \(\tilde b\). At zero corrections its Jacobian in \((a,\tilde b)\) is \([\varphi'(z),e(z)]\), uniformly invertible near the origin.

On the delayed side, Taylor expansion at \(\varphi(X(z))\), with \(V(X(z))=X'(z)V(z)\), gives
\[
 \frac{R(z)}{V(z)}
      +D H_h(\varphi(X(z)))e(X(z))X'(z)b+V(z)b^2 A(z,h,b).
\]
By Parts 2 and 3 this equals
\[
 e(z)r(h)X'(z)^2 b
   +V(z)\{z^{K-1}A_0(z,h)+bA_1(z,h)+b^2A_2(z,h,b)\}.
\]
Every \(A\) here is holomorphic. Apply the local analytic inverse and subtract its value at \(e(z)r(h)X'(z)^2 b\), which is exactly \((0,r(h)X'(z)^2 b)\). The subtraction factors by the input difference using the integral of the inverse derivative. Replacing \(V(z)\) by \(\Phi_d'(\xi)V(\xi)\) and \(z\) by a unit times \(\xi\) proves (1). In particular the slow change carries the full factor \(V\) even for terms linear in a delayed fast perturbation. No invertibility assertion on division by a vanishing analytic function is needed.


## 5. Bounds and selection at the terminal end

On a smaller product of complex disks the coefficients in (1) and their first derivatives are bounded. In particular
\[
 \begin{aligned}
 |g|&\le C |V(\xi)|\big(|\xi|^{K-1}+|b|\big),\\
 |l|&\le C (|h|+|\xi|^2)|b|+C |V(\xi)|\big(|\xi|^{K-1}+|b|\big),\\
 g(0,h,d,b)&=0,\qquad l(0,h,d,b)=(r(h)e^{-h}-r_0)b .
 \end{aligned}
\]
If the unperturbed linear term \(r_0 b\) is assigned the exponential weight \(e^\pi\) per fast edge, its weighted modulus \(r_0 e^\pi=e^{\pi-4\alpha(0)}\) is strictly below one by \(\alpha(0)>.95\). Uniformly small perturbations of that coefficient preserve the strict inequality by continuity. Terms with at least one power of the incoming time \(d\) in \(l\) have a factor \(V\) since \(\Phi_d(\xi)-\xi\) is divisible by \(dV(\xi)\).

The coefficient of \(\xi\) in \(\varphi\) is exactly \(f_1(h)\) for every small mesh. In particular
\(\varphi-f_{\le L}=O(\xi^{K+1})\) uniformly. For \(h\ge0\) real on the physical right ray, \(|V(\xi)|\ge c|\xi|^3\) at the real signed coordinate. Therefore any fixed chart proposal of degree at least \(K\) differs from \(\varphi\) by \(O(|\xi|^{K+1})\), which gives \(d,b=O(|\xi|^{K-2})\) after normalized inversion. The state prefix estimate applies to the degree-\(m\) terminal charts on the strict inner circles of Sections 479–480 as well, with constants independent of \(m\) for fixed \(K\). Indeed use the individual bounded coefficients up to a fixed \(j_0\) with \((1-3\eta)j_0>K+1\), then the summable geometric majorant on the outer chart circle for the rest, and divide by \(\xi^{K+1}\) by the maximum principle. The normalized estimate uses only the real terminal path. At complex roots of the generator no such division of an arbitrary state error is asserted. Consequently those real terminal data have vanishing normalized time discrepancy at infinity. For each fixed small positive \(h\), the exact right-germ solution also has state discrepancy \(O_h(\xi^2)\) by the common linear term. Division by \(V(\xi)\asymp_h \xi\) then gives vanishing corrections at its right end. Imposing \(d,b\to0\) preserves the physical gauge and introduces no constant time translation.

