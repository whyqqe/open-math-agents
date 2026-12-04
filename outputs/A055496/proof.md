# A certified interval for the prime-doubling limit

Start with $U_0=L_0=2$. Let $U_{n+1}$ be the least prime greater than $2U_n$, and let $L_{n+1}$ be the greatest prime less than $2L_n$. Then $U_n/L_n$ increases to a limit $c$ satisfying

$$
5.1648264<c<5.164826493.
$$

In particular, $c$ belongs to the half-open interval $[5.1648264,5.1648265)$ in the Lean statement. Thomas Ordowski conjectured the decimal prefix in 2015. [OEIS A055496](https://oeis.org/A055496)

## Finite prime bounds

Both prime-selection functions are nondecreasing in their argument. Thus one can bound the upper sequence from above and the lower sequence from below by choosing *any* primes $u_{n+1}>2u_n$ and $l_{n+1}<2l_n$, starting at $u_0=l_0=2$. Induction gives $U_n\le u_n$ and $l_n\le L_n$. On the other hand $U_{n+1}>2U_n$ and $0<L_{n+1}<2L_n$, so the actual ratio is increasing.

The finite certificate proves the following integer facts.

| Index | Upper prime | Lower prime | What is certified |
|---:|---:|---:|---|
| 45 | 110477914016779 | 21390440900033 | Both are the exact recurrence values. |
| 1700 | $3620140286503490917\cdot 2^{1640}+1$ | $700921967410325653\cdot 2^{1640}+1$ | These are respectively an upper bound for $U_{1700}$ and a lower bound for $L_{1700}$. |

Cross multiplication gives $U_{45}/L_{45}>5.1648264$ and $U_{1700}/L_{1700}<5.16482641$. The lower certificate at index 1700 exceeds $2^{1699}$.

Every step in the two auxiliary chains is supplied in [certificate.json](certificate.json) and checked by [verify.py](verify.py). Up to index 45 it also tests every skipped integer for a nontrivial divisor. For the primes through index 129, the certificate recursively supplies the prime factors of $p-1$ and an integer $a$ with $a^{p-1}\equiv1\pmod p$ and $\gcd(a^{(p-1)/q}-1,p)=1$ for each prime $q\mid p-1$. For any prime divisor $r$ of $p$, these conditions force $a$ to have order $p-1$ modulo $r$. Hence $p-1\mid r-1$, so $r=p$. The recursion terminates at 2.

From index 130 each prime has the form $p=k2^m+1$, with $k$ odd and $0<k<2^m$. The certificate supplies $a$ such that $a^{(p-1)/2}\equiv-1\pmod p$. For each prime divisor $r$ of $p$, the order of $a$ modulo $r$ divides $k2^m$ and does not divide $k2^{m-1}$. Thus $2^m\mid r-1$ and $r\ge2^m+1>\sqrt p$. A composite integer always has a prime divisor at most its square root. This proves the primality of each witness.

## Prime gaps along the infinite tail

Write $\theta(x)=\sum_{p\le x}\log p$ and $E(x)=|\theta(x)-x|/x$. We use the following two unconditional estimates.

1. If $\log x\ge1000$, then $E(x)\le1.6\cdot10^{-12}$. Fiori, Kadiri and Swidinsky give $1.5907\cdot10^{-12}$ in Table 3 at $\log x_0=1000$. [Fiori–Kadiri–Swidinsky, *Sharper bounds for the error term in the Prime Number Theorem*](https://arxiv.org/pdf/2206.12557)
2. With $t=\log x$, one has $E(x)\le 9.4\,t^{1.515}\exp(-0.8274\sqrt t)$ for $x\ge2$. This is Corollary 1.2, using the first row of Table 1 and $A_1=A+0.01$. [Johnston–Yang, *Some explicit estimates for the error term in the prime number theorem*](https://arxiv.org/pdf/2204.01980)

For $t\ge2700$, the second bound is at most $4\cdot10^{-13}(2700/t)^8$. Indeed, $t^{8+1.515}\exp(-0.8274\sqrt t)$ decreases there, since $0.8274\sqrt t/2>9.515$. At $t=2700$ use $2700^{0.515}<60$, $\sqrt{2700}>51.96$, and the first 101 terms of the exponential series at $0.8274\cdot51.96$ to verify the stated inequality. The verifier checks these rational comparisons.

For $n\ge1700$ define

$$
\epsilon_n=
\begin{cases}
1.6\cdot10^{-12},&1700\le n<4000,\\
4\cdot10^{-13}(4000/n)^8,&n\ge4000,
\end{cases}
\qquad r_n=1+2.01\epsilon_n.
$$

Whenever $\log y\ge0.68n$, we have $E(y)\le\epsilon_n$. In the first range $0.68n>1000$. In the second, $0.68n\ge2720$ and $2700/(0.68n)\le4000/n$.

We show inductively that $\log L_n\ge0.68n$ for $n\ge1700$. The certificate gives the base case since $1699\log2>0.68\cdot1700$. For the step, if $y\ge L_n$, the bounds just proved imply

$$
\theta(r_ny)-\theta(y)
\ \ge\ y\big((1-\epsilon_n)r_n-(1+\epsilon_n)\big)>0.
$$

The last factor equals $0.01\epsilon_n-2.01\epsilon_n^2>0$. Hence $(y,r_ny]$ contains a prime. Apply this first at $y=2U_n$ and then at $y=2L_n/r_n$. Both arguments are at least $L_n$, since $U_n\ge L_n$ and $r_n<2$. The even integer $2L_n>2$ is composite, so the prime in the second interval is strictly below it. Therefore

$$
U_{n+1}\le2r_n U_n,\qquad L_{n+1}>2L_n/r_n.
$$

Since $2/r_n>1.99>e^{0.68}$, the latter inequality proves the induction step. Dividing the two inequalities now gives

$$
0<\log\frac{U_{n+1}/L_{n+1}}{U_n/L_n}
\le 2\log r_n\le4.02\epsilon_n.
$$

## Summing the errors

The decreasing function $(4000/x)^8$ has integral $4000/7$ over $[4000,\infty)$. Thus the sum of all logarithmic increments starting at index 1700 is at most

$$
4.02\left(2300\cdot1.6\cdot10^{-12}
+4\cdot10^{-13}(1+4000/7)\right)<1.6\cdot10^{-8}.
$$

The positive ratios are increasing and bounded above, so they converge. Put $h=1.6\cdot10^{-8}$. Using $e^h\le1/(1-h)$ and the two certified ratios gives

$$
5.1648264<\frac{U_{45}}{L_{45}}\le c
\le\frac{5.16482641}{1-h}<5.164826493<5.1648265.
$$

This proves the claimed limit and its decimal prefix. ∎

To reproduce the finite part, place the JSON file next to the verifier and run **python verify.py** with Python 3.9 or later. It uses only the standard library and exits with an error if a certificate check fails.
