# Prime rows below successive doubles (OEIS A229607)

Let $b=2$. Each row starts with the least prime absent from all earlier rows. From a term $p$, take the greatest prime strictly below $bp$. Write $p_n$ for the term at index $n$, with $p_0$ the start. We prove that $v_n=p_n/b^{n+1}$ has a limit in every row. For the first four rows the limits belong to the following open intervals, which imply the half-open bounds in the Lean statement. The decimal predictions are due to Clark Kimberling. [OEIS A229607](https://oeis.org/A229607)

| Row | Start | Exact term at index 115 | Interval containing the limit |
|---:|---:|---:|---|
| 1 | 2 | 25253375289993706023845042850243433 | $(0.303976, 0.303977)$ |
| 2 | 11 | 353004552142861262483536333455636133 | $(4.249137, 4.249138)$ |
| 3 | 17 | 569691096692947473145561736007724343 | $(6.857407, 6.857408)$ |
| 4 | 29 | 1016461507150880524697362801341681139 | $(12.235210, 12.235211)$ |

## Controlling all later prime gaps

Put $\theta(x)=\sum_{p\le x}\log p$ and $E(x)=|\theta(x)-x|/x$. We use two unconditional estimates.

* If $\log x\ge75$, then $E(x)\le 2.2\cdot10^{-12}$. The last column of Table 2 at 75 gives $2.1928\cdot10^{-12}$. [Fiori, Kadiri and Swidinsky, *Sharper bounds for the error term in the Prime Number Theorem*](https://arxiv.org/pdf/2206.12557)
* For $t=\log x$ and $x\ge2$, we have $E(x)\le9.4\,t^{1.515}e^{-0.8274\sqrt t}$. Use Corollary 1.2 with the first row of Table 1. [Johnston and Yang, *Some explicit estimates for the error term in the prime number theorem*](https://arxiv.org/pdf/2204.01980)

For $t\ge2700$ the latter bound is at most $4\cdot10^{-13}(2700/t)^8$. Indeed $t^{9.515}e^{-0.8274\sqrt t}$ is decreasing there, by logarithmic differentiation. At $t=2700$ use $2700^{0.515}<60$, $\sqrt{2700}>51.96$ and the exponential series through degree 100 at $0.8274\cdot51.96$. The attached verifier checks the resulting rational inequality.

Set

$$
\epsilon_n=\begin{cases}
2.2\cdot10^{-12},& n<4000,\\
4\cdot10^{-13}(4000/n)^8,& n\ge4000,
\end{cases}
\qquad r_n=1+2.01\epsilon_n.
$$

If $\log y\ge\max(75,0.68n)$ then $E(y),E(r_ny)\le\epsilon_n$. For $n\ge4000$ this follows from $0.68n\ge2720$ and $2700/(0.68n)\le4000/n$. It follows that

$$
\theta(r_ny)-\theta(y)\ \ge\
y\big((1-\epsilon_n)r_n-(1+\epsilon_n)\big)
=y\epsilon_n(0.01-2.01\epsilon_n)>0.
$$

Consequently $(y,r_ny]$ contains a prime.

If $\log p_n\ge\max(75,0.68n)$, apply this interval estimate with $y=bp_n/r_n\ge p_n$. Its right endpoint $bp_n$ is composite, so the next row term satisfies
$$
bp_n/r_n<p_{n+1}<bp_n.
$$
In particular $p_{n+1}/p_n>b/r_n>1.99>e^{0.68}$. The growth condition propagates by induction, and $0<\log(v_n/v_{n+1})\le2.01\epsilon_n$.

For any row, $v_n$ is positive and decreasing, so it converges. For completeness, each successive row start exists. Bertrand's postulate gives a prime in $(p,2p)$ for every prime $p$, so the row grows strictly and eventually reaches $e^{75}$. From that point apply the preceding prime-interval argument with the fixed error $2.2\cdot10^{-12}$ to get growth by a factor greater than $1.99$ at each step. A finite union of rows therefore contains $O(\log x)$ primes up to $x$, whereas the prime number theorem gives $\pi(x)\sim x/\log x$. Some prime is left for the next start.

## A certificate for the four decimal intervals

Use $N=115$. Each terminal integer $p_N$ in the table exceeds $2^{114}$, so $\log p_N>114\cdot0.69>\max(75,0.68N)$. The prime-gap estimate therefore holds at every subsequent index. Since $(4000/x)^8$ is decreasing and integrates to $4000/7$ on $[4000,\infty)$, the total absolute change in $\log v_n$ from $N$ onward is at most

$$
2.01\left((4000-N)\,2.2\cdot10^{-12}
+4\cdot10^{-13}(1+4000/7)\right)< h,\qquad h=1.8\cdot10^{-8}.
$$

Write $V=p_N/b^{N+1}$. The row limit $c$ satisfies $(1-h)V\le c\le V$, since $e^{-h}\ge1-h$. For each row the verifier checks by cross multiplication that **both** endpoints of this rational enclosure lie strictly inside the interval displayed in the table.

The finite computation uses [certificate.json](certificate.json) and [verify.py](verify.py). Run **python verify.py** in the problem directory with Python 3.9 or later. It requires only the standard library. The exact terms in each row and the prime certificates are included, so they need not be found again.

Here is why the checks suffice. For each proposed prime $p>2$, recursively verify all prime factors of $p-1$, then check $a^{p-1}\equiv1\pmod p$ and $\gcd(a^{(p-1)/q}-1,p)=1$ for each prime $q\mid p-1$. If $r$ is a prime divisor of $p$, these checks force the order of $a$ modulo $r$ to equal $p-1$, so $p-1\mid r-1$ and $r=p$. For every odd integer $u$ skipped between a proposed next prime and the composite endpoint, write $u-1=2^j d$ with $d$ odd. The verifier finds a base for which $a^d\not\equiv1\bmod u$ and none of its successive squares through exponent $u-1$ equals $-1\bmod u$. This cannot occur for a prime $u$ with $1<a<u$, by Fermat's theorem and the two square roots of 1 in an odd prime field. Even skipped integers are checked directly.

Finally the verifier enumerates all primes up to the largest of the four starts by trial division. At each new row it checks that the chosen start is the least such prime missing from the earlier prefixes. Those prefixes end above the largest start, and all rows are strictly increasing, so examining a longer prefix cannot change the selection. This establishes the four exact prefixes and completes the proof. ∎
