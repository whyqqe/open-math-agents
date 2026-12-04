# A first-order Euler–Maclaurin proof for a truncated zeta sum

**MathOverflow 419384, asked by Harald A. Helfgott.** Let \(s=\sigma+it\). The question asks for an alternative proof of the classical truncation formula for \(\zeta(s)\), asks whether the estimate can be made uniform as \(\sigma\) approaches zero, and requests a reference for an explicit constant. The following proof uses first-order Euler–Maclaurin and rotates the Fourier integrals into the imaginary direction. It also computes the limiting error when \(t=6N\).

## The estimate

For every real \(x\ge1\), every \(\sigma\ge0\), and every real \(t\) with \(|t|\le6x\) and \(s\ne1\),
\[
\boxed{\left|\zeta(s)-\sum_{1\le n\le x}n^{-s}
                   -\frac{x^{1-s}}{s-1}\right|\le6x^{-\sigma}.}
\tag{1}
\]
All powers of positive real numbers use the real logarithm. The constant applies to integer and noninteger cutoffs alike.

### 1. The integral remainder

Fix a positive integer \(M\). With the principal logarithm in the right half-plane, put \(f(z)=z^{-s}\). Then
\[
\zeta(s)-\sum_{n<M,\ n\ge1}n^{-s}
=\frac{M^{1-s}}{s-1}+\frac{M^{-s}}2+
i\int_0^\infty\frac{f(M+iy)-f(M-iy)}{e^{2\pi y}-1}\,dy .
\tag{2}
\]

Here is a derivation showing exactly which order of summation is needed. Initially take \(\sigma>1\). First-order Euler–Maclaurin gives
\[
\sum_{n=M}^{\infty} f(n)
=\int_M^\infty f(u)\,du+\tfrac12 f(M)
 +\int_M^\infty(\{u\}-\tfrac12)f'(u)\,du .
\]
Replace the sawtooth by its Abel-damped Fourier series
\(-\sum_{j\ge1} r^j\sin(2\pi j u)/(\pi j)\), \(0<r<1\). These functions are bounded uniformly in \(r,u\), by the imaginary-part formula for \(\log(1-r e^{2\pi i u})\). They converge to the sawtooth away from integers. Since \(f'\) is integrable, dominated convergence recovers the remainder as \(r\uparrow1\).

For each \(j\), integration by parts changes its contribution to
\(2r^j\int_M^\infty f(u)\cos(2\pi j u)\,du\). Write the cosine as two exponentials and rotate their rays about \(M\) upward and downward, respectively. The integrands are analytic throughout the quarter-disks. On the quarter-circles of radius \(R\), the exponential factors have modulus at most one and \(f\) is \(O_s(R^{-\sigma})\), so the arc integrals tend to zero. Because \(M\) is an integer, the two rotated integrals together give
\[
 i r^j \int_0^\infty
       [f(M+iy)-f(M-iy)]e^{-2\pi j y}\,dy .
\]
The bracket is \(O_{s,M}(y)\) at zero and grows at most polynomially at infinity. Thus its absolute value divided by \(e^{2\pi y}-1\) is integrable. Summing the geometric series and taking \(r\uparrow1\) proves (2) for \(\sigma>1\). The same majorants can be chosen uniformly on compact sets of \(s\), with the integral defining an entire function of \(s\). Analytic continuation proves (2) for every \(s\ne1\).

### 2. A bound independent of the real part

Set \(M=\lfloor x\rfloor+1\). First suppose \(0\le\sigma\le2M\). For \(v\ge0\), let \(\theta=\arctan(v/M)\). The sum of the magnitudes of the two vertical derivatives is
\[
 |s|\,|M+iv|^{-\sigma-1}\big(e^{t\theta}+e^{-t\theta}\big)
 \le 2|s|M^{-\sigma-1}\cosh(6v),
\]
because \(|t|\theta\le6v\). Integrating along the two segments from \(M\) bounds the bracket in (2) by
\[
 \frac{|s|}{3M}\,M^{-\sigma}\sinh(6y).
\]
We need only an elementary estimate for one positive integral. Expanding the denominator as a geometric series and using monotone convergence gives
\[
 I=\int_0^\infty\frac{\sinh(6y)}{e^{2\pi y}-1}\,dy
   =\sum_{j=1}^{\infty}\frac6{4\pi^2j^2-36}<2 .
\]
Indeed, \(\pi>3.14\) bounds the first term by \(7/4\). For \(j\ge2\) the terms are at most \(1/[6(j^2-1)]\), whose sum is \(1/8\) by telescoping.

Now \(|s|/M\le\sqrt{40}\). Also
\[
 \left|\frac{M^{1-s}-x^{1-s}}{s-1}\right|
 =\left|\int_x^M u^{-s}\,du\right|\le x^{-\sigma}.
\]
The half-endpoint and the integral in (2) therefore give the bound
\((1+\tfrac12+2\sqrt{40}/3)x^{-\sigma}<6x^{-\sigma}\).

If \(\sigma>2M\), the original Dirichlet series is absolutely convergent. The integral test bounds its tail from \(M\) by \(M^{-\sigma}+M^{1-\sigma}/(\sigma-1)\). Since \(|s-1|\ge\sigma-1\) and \(x\le M\), the left side of (1) is at most
\[
 x^{-\sigma}\left(1+\frac{2M}{\sigma-1}\right)<3x^{-\sigma}.
\]
This proves (1) over the full stated domain.

## How small could the constant be?

There is an obstruction already on a single vertical line. Fix \(\sigma\ge0\), take an integer cutoff \(N\), and put \(s_N=\sigma+6Ni\). Let \(R_N\) denote the expression inside the absolute value in (1) for \(x=N,s=s_N\). Apply (2) with \(M=N\) and subtract the term \(N^{-s_N}\) to include \(N\) in the finite sum. For each fixed \(y>0\),
\[
 (1\mathbin{\pm}iy/N)^{-s_N}\ \longrightarrow\ e^{\pm6y},
\]
by expanding the logarithm to first order at \(1\). After multiplication by \(N^{s_N}\), the difference in the integral is dominated by a constant times \(\sinh(6y)\), by the vertical-derivative bound above, since \(|s_N|/N\) stays bounded. Hence
\[
 \lim_{N\to\infty}N^{s_N}R_N
 =-\tfrac12+2iI
 =-\tfrac12+i\left(\tfrac16-\tfrac12\cot 3\right).
\]
The final equality follows from the partial fractions of the cotangent,
\(\cot z=z^{-1}-2z\sum_{j\ge1}(\pi^2j^2-z^2)^{-1}\), at \(z=3\).
In particular every uniform constant in (1) is at least
\(\sqrt{1/4+(1/6-\tfrac12\cot3)^2}\), approximately \(3.71\).

## References and scope

- H. A. Helfgott, [the original MathOverflow question](https://mathoverflow.net/questions/419384).
- E. C. Titchmarsh, *The Theory of the Riemann Zeta-function*, 2nd ed., [Theorem 4.11](https://sites.math.rutgers.edu/~zeilberg/EM18/TitchmarshZeta.pdf#page=43), gives the classical uniform order of the error below the first resonance. Formula (2) is the classical Abel–Plana formula specialized to the zeta tail.
- For a published-on-arXiv explicit comparison, J. Arias de Reyna, [*On the approximation of the zeta function by Dirichlet polynomials*, Theorem 6 and Remark 7](https://arxiv.org/html/2406.16667v1#S3), gives \(29/14\) in the narrower range \(0<t\le x\) and discusses the wider range. Equation (1) supplies a concrete constant for the question's choice \(|t|\le6x\). The proof makes no priority claim for the underlying truncation estimate or for Abel–Plana summation.
