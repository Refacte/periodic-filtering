# The sharp growth law at small noise

Let \(C_N(D)\) be the largest size of \(S_D\) among banks with at most \(N\) poles. For \(D>0\), let \(C(D)\) allow any finite number of poles. Then, as \(D\downarrow0\),
\[
 \boxed{\ C(D)=\log_4\log_2(1/D)+O(1).\ }
\]
In fact, uniformly for all \(N\ge1\),
\[
 C_N(D)=\min\{2(N-1),\log_4\log_2(1/D)\}+O(1).
\]
The upper estimates follow from the rank bound and the fourth-power hierarchy. The latter gives \(D<(1/400)^{4^{k-1}}\) for \(k\ge1\) required coordinates. It also guarantees that the unrestricted maximum is finite at positive width.

The explicit example with rate ratio 256 gives the correct order. To recover the coefficient we bring the ratio down to 16 with a small correction at each stage. We also use a sharper form of the lower estimate on \(Z_j\) involving just one step of the density instead of two.

## Rates and moment scales

Take \(n\ge1\) and use the even case \(r_i=4i-2\), \(1\le i\le n\). Set \(L_n=M\), where \(M\ge1024\) is a sufficiently large absolute constant fixed below. Work backwards with
\[
 L_i=16L_{i+1}+32\sqrt{L_{i+1}},\qquad
 E_i=4L_{i+1}+4\sqrt{L_{i+1}}\quad(i<n),\qquad E_n=L_n/8.
\]
Set \(\theta_n=1/8\) and \(\theta_i=(E_i+(3+\theta_{i+1})L_{i+1})/L_i\). Then \(16L_{i+1}\le L_i\le17L_{i+1}\) and \(1/8\le\theta_i\le1/2\) by induction. Before normalizing, take
\[
 p(t)=2^{-t/(4n+4)}+\sum_{i=1}^n2^{L_i(r_i+\theta_i-t)}.
\]

All logarithms in the following estimates are base two. All constants in estimates are independent of \(n,i,M\) once \(M\) exceeds a fixed absolute minimum. Indeed, fix a block \(i\), write \(r=r_i,\ L=L_i,\ E=E_i,\ L'=L_{i+1}\) with \(L'=0\) at the last block, and set \(f_j=\log_2 p(j)\). At \(j=r-2,r-1,r\),
\[
 f_j=L(r+\theta_i-j)+O(1).
\]
At \(j=r+1,\ldots,r+4\) use the next spike in the same formula with its own parameters, or \(f_j=O(1)\) for the last block. To verify the first estimate, the current exponent at \(r\) exceeds the next by \(E-L'\) when there is a next spike. Its advantage increases to the left. Starting with the next spike, the successive positive exponents decrease at least by a factor of six, since the distance factors start above four, increase by four up to a change in the offset of at most one half, and each rate ratio is at least sixteen. Their powers of two sum to at most twice the first. Earlier spikes have exponents at most \(-L_h\) at these three knots and contribute a bounded sum. The same argument applies at \(r+1\), three steps before the next center, since there the current spike has exponent at most \(-L/2\). Beyond the final spike the slow term stays between \(1/2\) and one on the knots in use.

Moreover
\[
 \log_2 m_j=f_j+O(\log L),\qquad
 p(j-\delta)\le C p(j)\quad
 (j=r,r+2,\ 0\le\delta\le1/L)
\]
for an absolute \(C\), with the moment estimate valid on all the knots just listed. For the lower moment bound integrate the dominant component up to \(1/L\), losing at most a factor \(4L^2\), and use \(m_j\le p(j)/2\) for the upper bound. For the small displacement every component of rate at most \(L\) grows by a factor at most two. The faster components still have a bounded sum.

Consequently, for \(j=r-2,r,r+2\),
\[
 \log_2(m_j/m_{j+1})=f_j-f_{j+1}+O(\log L)
 =
 \begin{cases}
 L+O(\log L)&j=r-2,\\
 E+O(\log L)&j=r,\\
 L'+O(\log L)&j=r+2.
 \end{cases}
\]
The middle equality of scales uses the definition of \(\theta_i\), and at the last block follows from \(\theta_n=1/8\).

## The local lower estimate

We claim, for \(j=r,r+2\),
\[
 Z_j\ge 2^{-4(f_j-f_{j+1})-O(\log L)} .
\]
If \(Z_j\ge L^{-2}\), this follows by monotonicity. Otherwise use the lower-bound argument for (1) in the separated-rate proof. Enlarge \(M\) so that \(L^{-2}<2^{-32}\). We have \(e_j\le2 Z_j^{1/4}\) and \(t_{j+1}>1/2\). When \(x_j<0\), the preceding crossing is within \(\sqrt{Z_j}\le1/L\) of knot \(j\). We may thus replace \(P\) in that argument by \(p(j-1/L)\), which bounds the density on the entire remaining interval. It follows that
\[
 x_{j+1}\le 6 Z_j^{1/4}p(j-1/L)\le 6 C Z_j^{1/4}p(j).
\]
To bound the same height below, evaluate the kernel in cell \(j+1\) at its midpoint. It is positive there, so the Green formula and monotonicity give
\[
 x_{j+1}+x_{j+2}\ge\int_0^{1/2}v p(j+1+v)\,dv\ge m_{j+1}/4 .
\]
For \(i<n\), \(f_{j+1}-f_{j+2}=L'+O(1)\) for both choices of \(j\). Thus \(x_{j+2}\le 2m_{j+2}\le m_{j+1}/8\) for sufficiently large \(M\), since \(L\le17 L'\). For \(i=n\), the original curvature comparison gives \(x_{j+1}\ge p(j+2)/8\ge1/16\), while \(p(j+1)\) is bounded above. In both cases
\(x_{j+1}\ge 2^{f_{j+1}-O(\log L)}\), proving the claim.

## Passing through all blocks

The starting bounds (2) of the separated-rate proof give
\[
 d_{r-2}\le 2^{-4L+O(\log L)},\qquad d_r\le 2^{-4E+O(\log L)}.
\]
We prove in order of increasing block index
\[
 X_{r-2}\le 2^{-L+O(\log L)},\qquad
 X_r\le 2^{-E+O(\log L)} .
\]
For the first block use \(X_0\le10m_1/m_0\). At each new block the preceding bound on \(X_{r-4}\) has exponent
\(-E_{i-1}+O(\log L_{i-1})=-4L-4\sqrt L+O(\log L)\).
Use \(X_{r-2}^4\le625(X_{r-4}+d_{r-2})\). The second estimate follows in turn from \(X_r^4\le625(X_{r-2}+d_r)\), since \(4E\le L\).

For clarity, a common error allowance \(B\log L\) in these two inductive bounds suffices. Choose \(B\ge10\) larger than the absolute constants in the starting estimates. The preceding allowance is at most \(2B\log L\) since \(L_{i-1}\le17 L\). Each fourth-root step divides the larger allowance by four and adds at most \((\log 1250)/4\), so errors cannot accumulate across the blocks.

Subtract the estimates for \(X\) from the respective lower estimates for \(Z\). For \(i<n\) the margins in the exponents are
\[
 L-4E=16\sqrt{L'},\qquad E-4L'=4\sqrt{L'}.
\]
For the last block they are \(L/2\) and \(L/8\). They exceed all the combined logarithmic allowances by at least one for a single sufficiently large choice of \(M\), independent of \(n\). Thus
\[
 d_r\ge 2^{-4E-O(\log L)},\qquad
 d_{r+2}\ge 2^{-4L'-O(\log L)} .
\]
In particular all \(2n\) indicated lags have depth at least \(2^{-C_1 L_1}\) for an absolute \(C_1\).

Finally,
\[
 L_1=16^{n-1}M\prod_{i=1}^{n-1}(1+2/\sqrt{L_{i+1}})\le C_2\,16^n ,
\]
since \(L_{i+1}\ge16^{n-i-1}M\) and the logarithms of the factors have a summable geometric bound. Hence some absolute \(C_3>0\) guarantees \(2n\) required coordinates with \(n+1\) poles whenever \(0\le D\le2^{-C_3 16^n}\), increasing the constant to make the depth inequalities strict. Taking the largest such \(n\le N-1\), with zero as the fallback, gives the asserted lower bound. Without a pole budget the same choice gives the unrestricted result.

## Explicit error bounds in the growth law

Here are constants to remove the unspecified starting scale from this result. Put \(M=2^{20}\) and let \(F_j\) be the designated exponent at the integer \(j\), taking zero when only the final background remains. With \(\delta_j=F_j-F_{j+1}\), the three drops at \(r-2,r,r+2\) are exactly \(L,E,L'\). The geometric estimates above give
\[
 2^{F_j-1}\le p(j)\le 2^{F_j+2},\qquad
 2^{F_j-3}/L^2\le m_j\le2^{F_j+1}.
\]
Indeed the dominant spike and all its successors together contribute at most twice the largest power. Their exponents decrease by at least one even across the first gap \(E-L'\). The slow term and all decaying spikes each contribute at most one in total. In the last background cells use the slow term for the lower bound. The same split gives \(p(j-1/L)\le2^{F_j+3}\) at \(r,r+2\). Thus
\[
 d_j\le(96L^2)^4\,2^{-4\delta_j},\quad
 X_0\le160L_1^2\,2^{-L_1},\quad
 Z_j\ge2^{-4\delta_j-48}/L^8
\]
with the last inequality required only at \(r,r+2\). In fact for nonfinal blocks \(m_{j+2}/m_{j+1}\le16L^2 2^{-L'}\le1/16\) by \(L\le17L'\) and \(L'\ge M\). The midpoint and final-cell estimates give \(x_{j+1}\ge2^{F_{j+1}-6}/L^2\) in the small-\(Z_j\) case. Dividing by \(6\cdot 2^{F_j+3}\) and raising to the fourth power suffices. For larger \(Z_j\) use \(Z_j\ge L^{-2}\).

The common logarithmic allowance \(12\log_2 L\) covers these losses and is preserved by both fourth roots as above. The smaller nonfinal exponent margin satisfies \(4\sqrt{L'}>24\log_2(17L')+1\) at \(M\) and thereafter, by differentiation. Also \(M/8>24\log_2 M+1\). Thus every indicated depth is at least
\(2^{-L_1-12\log_2 L_1-1}>2^{-2L_1}\).
The product in \(L_1\) is at most \(\exp(8/(3\sqrt M))<2\), giving \(2L_1\le 2^{18}16^n\). Hence the construction works for
\[
                      0\le D\le 2^{-2^{18}16^n}.
\]
For \(0<D\le1/2\), set \(P=\log_4\log_2(1/D)\). Taking \(n\) to be the nonnegative part of the smaller of \(N-1\) and \(\lfloor(P-9)/2\rfloor\) gives
\[
 \boxed{\ \min\{2(N-1),P\}-11\le C_N(D)\le\min\{2(N-1),P\}.\ }
\]
When \(n=0\) the lower estimate uses only nonnegativity. For the upper estimate at positive count \(k\) use \(P>k-1+\log_4\log_2 400>k\). These are absolute bounds even as the pole budget varies.

