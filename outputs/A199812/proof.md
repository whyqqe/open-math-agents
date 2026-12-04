# The asymptotic number of parenthesized ordinal powers

Let \(a_n\) count the distinct ordinal values of binary expressions made from exactly \(n\) copies of \(\omega\) by ordinal exponentiation. Then
\[
 a_n\sim c\,d^n n^{-3/2},\qquad
 0.66486102<c<0.66486105,\qquad 2.95576528<d<2.95576530.
\]
These enclosures imply both half-open intervals in the Lean statement of A199812. The exact combinatorial identity below was conjectured by Vladimir Reshetnikov and has a separate upstream proof for A255170 by rleshner. We give a direct proof to specify which values occur with a prescribed number of leaves. [A199812](https://oeis.org/A199812) · [A255170 proof, PR 91390](https://github.com/lefttosolve2/open-math-agents/pull/91390)

## Counting values with exactly \(n\) leaves

Write \(V(\alpha)=\omega^{\omega^\alpha}\). The atom has value \(V(0)\), and the ordinal exponent laws give
\[
 V(\alpha)^{V(\beta)}
 =\omega^{\,\omega^\alpha\cdot\omega^{\omega^\beta}}
 =V(\alpha+\omega^\beta).
\]
The map \(V\) is strictly increasing. Consequently it suffices to count indices, starting with \(0\) and using \((\alpha,\beta)\mapsto\alpha+\omega^\beta\).

Encode each finite unordered rooted tree by listing its children's codes \(\beta_1\ge\cdots\ge\beta_s\) and taking \(\sum_{j=1}^s\omega^{\beta_j}\). A leaf has code zero. Uniqueness of Cantor normal form, with repeated summands written out, recovers the multiset of child codes and then their subtrees by induction. Thus distinct tree shapes have distinct codes. Appending \(\omega^\beta\) to a code removes exactly the terminal children with codes strictly below \(\beta\), and attaches the tree coded by \(\beta\). Hence every expression has a tree code whose number of vertices is at most the number of expression leaves. Conversely a tree with \(m\) vertices has a representation with exactly \(m\) leaves. Start with one atom for its root and successively exponentiate by minimal expressions for its children in nonincreasing order of code. No child is removed, and induction gives the stated cost.

If the code is infinite, its first child code \(\beta\) is positive. Before attaching that child we may attach any number \(h\) of extra leaves of code zero. The first positive child erases all of them, since \(h+\omega^\beta=\omega^\beta\). Thus a tree with infinite code and \(m\) vertices is represented at every leaf count \(n\ge m\). A finite code \(j\) requires exactly \(j+1\) leaves. Indeed, only the atom gives zero. To end at a positive finite ordinal, the last operation must have right index zero and left index \(j-1\). This proves the assertion by induction on \(j\).

Let \(t_m\) be the number of unordered rooted trees on \(m\) vertices. Among the trees of each size \(m\) precisely one has finite code, namely the root with \(m-1\) leaf children. Exactly one finite code occurs at leaf count \(n\). It follows for every \(n\ge1\) that
\[
                 a_n=1-n+\sum_{m=1}^{n}t_m.                 \tag{1}
\]

## The leading term

Set \(T(x)=\sum_{m\ge1}t_m x^m\), \(H(x)=\sum_{j\ge2}T(x^j)/j\) and \(D(x)=xH'(x)\). The rooted-tree multiset construction gives \(T=x\exp(T+H)\). Otter's rooted-tree asymptotic, in the singular-expansion form given by Genitrini, gives
\[
 t_n\sim b\,\rho^{-n}n^{-3/2},\quad
 T(\rho)=1,\quad \rho e^{1+H(\rho)}=1,\quad
 b=\sqrt{\frac{1+D(\rho)}{2\pi}}.
\]
For the last expression, the argument of the Cayley tree function is \(x e^{H(x)}\). Its derivative at \(\rho\), multiplied by \(e\rho\), is \(1+D(\rho)\). The square-root coefficient is therefore \(-\sqrt{2(1+D(\rho))}\), whose coefficient asymptotic supplies the factor \(1/(2\sqrt{\pi})\). [Genitrini, *Full asymptotic expansion for Pólya structures*, §§2 and 3.1](https://arxiv.org/pdf/1605.00837)

Put \(d=1/\rho>1\) and \(s_n=d^n n^{-3/2}\). Then \(s_n\) is eventually strictly increasing to infinity and \(s_{n-1}/s_n\to\rho\). Applying Stolz–Cesàro to \(\sum_{m\le n}t_m\) and \(s_n\) gives the limit \(b/(1-\rho)\), since \(t_n/(s_n-s_{n-1})\to b/(1-\rho)\). The linear correction in (1) divided by \(s_n\) tends to zero. This proves the claimed asymptotic with
\[
                 c=\frac{1}{1-\rho}\sqrt{\frac{1+D(\rho)}{2\pi}}. \tag{2}
\]

## Rational enclosures

The accompanying Python certificate evaluates the following bounds with exact fractions. The multiset product \(T=x\prod_{j\ge1}(1-x^j)^{-t_j}\) gives \(t_1,\ldots,t_{60}\) successively. For \(1\le l\le120\), the coefficient of \(x^l\) in \(H\) is
\[
 h_l=\sum_{\substack{j\mid l\\2j\le l}}\frac{j\,t_j}{l}.
\]
Every unordered rooted tree admits a plane ordering, so \(t_j\le\mathrm{Catalan}_{j-1}\le4^{j-1}\). Thus \(0\le h_l\le\sum_{j\le l/2}4^{j-1}\le 2^l\) at all degrees. At \(0<x<1/2\), write \(q=2x\) and \(N=120\). The errors after retaining degrees through \(N\) in \(H\) and \(D\) are bounded respectively by
\[
 \frac{q^{N+1}}{1-q},\qquad
 \frac{q^{N+1}(N+1-Nq)}{(1-q)^2}.
\]

At \(L=0.33832185689\) and \(U=0.33832185691\) the certificate obtains \(1+H(L)<\log(1/L)\) and \(1+H(U)>\log(1/U)\). It bounds the logarithm using the first 32 terms of \(2\sum_{k\ge0}v^{2k+1}/(2k+1)\), \(v=(1-x)/(1+x)\), and a geometric upper bound on the remainder. Monotonicity of \(1+H(x)+\log x\) identifies \(L<\rho<U\). Finally, both \(D(x)\) and \((1-x)^{-2}\) are increasing on this interval. The alternating arctangent series and Machin's identity enclose \(\pi\). Substitution of the resulting rational endpoints in (2), followed by squaring the proposed positive endpoints, gives
\[
 2.95576528<1/U<d<1/L<2.95576530,\qquad
 0.66486102<c<0.66486105.
\]
Running the accompanying verify.py in Python 3 reproduces these strict inequalities. This completes the proof.
