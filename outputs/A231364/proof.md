# The ninth and tenth terms of OEIS A231364

Let $F(n)$ be the sum of the integers in $[1,n]$ that do not divide $n$. List in increasing order all positive integers $n$ such that $F(n)=F(k)$ for some positive integer $k\ne n$. The ninth and tenth entries are **29,886,159** and **29,886,160**.

The values already appear in Charles R. Greathouse IV's 2013 computation for [OEIS A231366](https://oeis.org/A231366). The proof below independently verifies the two ranks in [A231364](https://oeis.org/A231364). It includes a bound on every possible partner and an exhaustive integer computation. The accompanying file [verify.cpp](verify.cpp) performs the complete finite step.

## Bounding every possible partner

Write $T_n=n(n+1)/2$ and let $\sigma(n)$ be the sum of all positive divisors of $n$. Partitioning $[1,n]$ into divisors and nondivisors gives $F(n)=T_n-\sigma(n)$.

If $1\le k<2^b$, pairing divisors by $d\mapsto k/d$ gives

$$
\frac{\sigma(k)}{k}=\sum_{d\mid k}\frac1d
\le\sum_{d=1}^{k}\frac1d\le b.
$$

Indeed, for each $j=0,\ldots,b-1$ the interval $[2^j,2^{j+1}-1]$ contributes at most $2^j/2^j=1$.

Put $N=29{,}886{,}160$. Take an equal-value pair $1\le n<k$ with $n\le N$. If $k\ge 2N+2$, the $N$ consecutive integers $k-N,\ldots,k-1$ lie strictly between $k/2$ and $k$, so none divides $k$. Their sum exceeds $N^2\ge T_N\ge F(n)$. This excludes every such $k$.

If $N+64\le k\le 2N+1<2^{26}$, then $\sigma(k)\le26k$, whereas

$$
T_k-T_N=\frac{(k-N)(k+N+1)}2\ge32(k+N+1)>26k.
$$

Thus $F(k)>T_N\ge F(n)$ in this range as well. Every partner we need therefore satisfies $k\le L=N+63=29{,}886{,}223<2^{25}$.

There is a further bound on the gap. For $k\le L$, one has $\sigma(k)\le25k$. If $k-n\ge52$, then $T_k-T_n\ge26(k+n+1)>25k$, so $F(k)>T_n\ge F(n)$. Hence every pair of interest has **$k-n\le51$**.

## Exhaustive integer calculation

Initialize $\sigma[1],\ldots,\sigma[L]$ to zero. For each $d=1,\ldots,L$, add $d$ to the entries at $d,2d,3d,\ldots\le L$. The final entry at $k$ receives each positive divisor of $k$ exactly once. Form $F(k)=T_k-\sigma[k]$.

Partition $[1,L]$ into consecutive blocks of 65,536 entries, with a possibly shorter last block. For a block $[a,b]$, sort the pairs $(F(j),j)$ over $\max(1,a-51)\le j\le b$ lexicographically. In each run with equal first component, report every pair of indices $n<k$ with $n\le N$ and $k\ge a$. Every eligible pair is reported exactly once, in the block containing $k$. The gap bound proves that this block includes $n$ in its extended range.

The verifier prints the following complete output. The divisor accumulators fit in 32 unsigned bits because $25L<2^{32}$, and $L(L+1)<2^{50}$ fits in the 64-bit triangular-number calculation.

| Smaller index | Larger index | Common value of $F$ |
|---:|---:|---:|
| 1 | 2 | 0 |
| 5 | 6 | 9 |
| 8,585 | 8,586 | 36,844,389 |
| 16,119 | 16,120 | 129,894,940 |
| 29,886,159 | 29,886,160 | 446,591,224,981,504 |

Every positive index at most $N$ with a partner occurs in this table, whether it is the smaller or larger member of its pair. The ten indices are distinct and already in increasing order when each row is read from left to right. The last row gives the ninth and tenth entries. In the zero-based indexing of the Lean statement these are $\mathrm{Nat.nth}\ P\ 8$ and $\mathrm{Nat.nth}\ P\ 9$, respectively. ∎

To reproduce the table with a C++17 compiler, run

```sh
c++ -O2 -std=c++17 verify.cpp -o verify
./verify
```
