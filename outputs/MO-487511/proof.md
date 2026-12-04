# An elementary finite certificate for the maximum of \(\psi(x)/x\)

**MathOverflow 487511, asked by Harald A. Helfgott.** Rosser's bound is classical. The question asks how much computation a Chebyshev-style proof needs in order to go below \(1.038821\). We give a specific sufficient computation. It evaluates a floor function at \(55\,000\) integers and sieves prime powers up to \(300\,000\). Both checks are performed by the accompanying [integer-arithmetic verifier](verify.py).

**Theorem.** Write \(\psi(x)=\sum_{p^j\le x,\ j\ge1}\log p\). For every \(x>0\),
\[
 \frac{\psi(x)}x\le\frac{\psi(113)}{113}<1.038821,
\]
with equality in the first inequality exactly at \(x=113\). For \(x\ge300\,000\), the proof gives \(\psi(x)/x<1.0384\).

## A factorial combination

Put \(D=275\), let \(c_d=\mu(d)\) for \(1\le d<D\), and set
\[
 c_D=-D\sum_{d<D}\frac{c_d}{d},\qquad
 f(u)=\sum_{d=1}^D c_d\lfloor u/d\rfloor,\qquad
 C=-\sum_{d=1}^D\frac{c_d\log d}{d}.
\]
All sums over \(d\) begin at 1. With \(\Lambda(p^j)=\log p\) and \(\Lambda(n)=0\) otherwise, factorial factorization gives the exact identity
\[
 F(x):=\sum_{d=1}^D c_d\log(\lfloor x/d\rfloor!)
      =\sum_{n\le x}\Lambda(n)f(x/n).
\tag{1}
\]
Indeed, the coefficient of \(\log p\) in \(\log(m!)\) is \(\sum_{j\ge1}\lfloor m/p^j\rfloor\). For \(x\ge D\), comparison of the increasing function \(\log v\) with its integral gives
\[
 |\log(\lfloor u\rfloor!)-(u\log u-u)|\le1+\log u\qquad(u\ge1).
\]
To see this, put \(m=\lfloor u\rfloor\). The difference between \(\log(m!)\) and \(\int_1^m\log v\,dv\) lies in \([0,\log m]\), while \(\int_m^u\log v\,dv\) lies in \([0,\log u]\). The defining cancellation \(\sum c_d/d=0\) now gives
\[
 F(x)\le Cx+(1+\log x)\sum_{d=1}^D |c_d|.
\tag{2}
\]

## Bounding what the factorials miss

Take \(L=55\,000\). Define \(h(0)=0\) and, for \(1\le k\le L\),
\[
 h(k)=\max(0,\,1-f(1),\,\ldots,\,1-f(k)).
\]
For \(k>L\), set \(h(k)=B=1+\sum_{c_d>0}c_d\). Indeed \(f(u)=-\sum c_d\{u/d\}\), so \(B\) bounds every deficit \(1-f(u)\). Since \(f(u)=f(\lfloor u\rfloor)\), the nonnegative increments \(\Delta h(k)=h(k)-h(k-1)\) satisfy
\[
 \psi(x)-F(x)\le\sum_{n\le x}\Lambda(n)h(\lfloor x/n\rfloor)
       =\sum_{k=1}^{L+1}\Delta h(k)\psi(x/k).
\tag{3}
\]

We use the elementary estimate \(\psi(y)\le2y\log2\). For \(N=2m\), every prime power in \((m,2m]\) contributes one to its prime's valuation in \(\binom{2m}{m}\), by the factorial valuation formula; all other contributions are nonnegative. Hence \(\psi(2m)-\psi(m)\le\log\binom{2m}{m}\le 2m\log2\). For \(N=2m+1\), the same argument on \((m+1,2m+1]\) uses \(\binom{2m+1}{m}\le2^{2m}\), since the two central coefficients are equal. Strong induction from \(N=1\) proves the estimate at integers, and taking \(\lfloor y\rfloor\) extends it to nonnegative real \(y\).

The three finite bounds needed from the verifier are
\[
 C<1.0007,\qquad \sum_{d=1}^D |c_d|<170,\qquad
 E:=\sum_{k=1}^{L+1}\frac{\Delta h(k)}{k}<0.0212.
\tag{4}
\]
Combining (2)–(4) with \(2\log 2<1.4\) gives
\[
 \frac{\psi(x)}{x}
 <1.0007+1.4(0.0212)+170\,\frac{1+\log x}{x}.
\]
The last fraction is decreasing for \(x>1\). Since \(\log 300\,000<13\), the right side is less than \(1.0384\) throughout \(x\ge300\,000\).

## The finite checks

Run \(\texttt{python verify.py}\) with Python 3 and ordinary assertions enabled. The script uses only integers and rational numbers. For (4) it computes \(\mu\) from \(\sum_{d\mid n}\mu(d)=\mathbf1_{n=1}\), then sieves the jumps \(f(k)-f(k-1)=\sum_{d\mid k,\ d\le D}c_d\). It adds a term to \(E\) each time \(h\) increases, including the final change to \(B\). An independent prime-power sieve checks
\[
 \begin{aligned}
 1.038820&<\psi(113)/113<1.038821,\\
 \psi(n)/n&<1.0384
       &&(1\le n\le300\,000,\ n\ne113).
 \end{aligned}
\]
These checks certify the continuous-variable maximum as well. For \(x\ge1\), \(\psi(x)=\psi(\lfloor x\rfloor)\); on each interval between consecutive integers with positive numerator, division by \(x\) strictly decreases the ratio. For \(0<x<1\) the numerator vanishes.

For clarity, the verifier encloses all logarithms by rational endpoints. It writes each positive integer as \(2^e v\), \(1\le v<2\), and uses for \(v\) and for 2 the identity
\[
 \log v=2\sum_{j\ge0}\frac{z^{2j+1}}{2j+1},\qquad
 z=\frac{v-1}{v+1}\in[0,1/3].
\]
At scale \(10^{10}\), rounding each of the first twelve terms downward loses less than twelve units in total. The omitted scaled tail is bounded by
\(2\cdot10^{10}/[25\cdot 3^{25}(1-1/9)]<1\).
These inequalities justify all rounding bounds in the script, including the strict comparison at 113.

## Historical scope

The result concerns the size and structure of an explicit elementary certificate. Earlier elementary estimates already give much stronger asymptotic bounds. The cutoff \(300\,000\) here is sufficient; its optimality is not asserted. See [Helfgott's question and the discussion of Sylvester and Diamond–Erdős](https://mathoverflow.net/questions/487511) and N. Costa Pereira, [*Elementary estimates for the Chebyshev function \(\psi(x)\) and for the Möbius function \(M(x)\)*, Acta Arithmetica 52 (1989), 307–337](https://doi.org/10.4064/aa-52-4-307-337).
