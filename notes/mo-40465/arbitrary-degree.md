# All algebraic degrees occur at the same rational argument

For every integer $m\ge2$, there is a regular language of symmetric tridiagonal matrices with entries in $\{-2,-1,0,1,2\}$ whose nullity generating function $F_m$ has an algebraic value of degree **exactly $m$ at $x=1/3$**. Only the automaton changes with $m$. The window size, entry bound and evaluation point are fixed. [Original question by Łukasz Grabowski, CC BY-SA 3.0](https://mathoverflow.net/questions/40465/regular-languages-of-matrices-and-their-generating-functions)

Use the [signed Dirichlet path matrices](signed-path.md). Their nullity counts balanced sign words, with one matrix per sign word. Restrict the signs to concatenations of two distinct blocks of the same length $L=2(m-1)$:
\[
 A=(+)^m(-)^{m-2},\qquad B=(-)^L.
\]
The sign sums of the blocks are $2$ and $-2(m-1)$. These words form a regular language. In terms of matrix windows, on reading the first window the machine reads its three recovered signs into a finite block recognizer. Every subsequent window verifies the usual two-sign overlap and sends its one new sign to that recognizer. It accepts at a block boundary. Fixed length makes the block decomposition unique.

A balanced block word with $k$ copies of $B$ has $(m-1)k$ copies of $A$. Its matrix has $Lmk-1$ rows. All such nonempty balanced words have at least four signs. Hence
\[
 F_m(x)=\sum_{k\ge1}\binom{mk}{k}x^{Lmk-1},\qquad
 1+xF_m(x)=H(x^{Lm}),\qquad H(z)=\sum_{k\ge0}\binom{mk}{k}z^k.
\]
All evaluations below converge absolutely, since the number of sign words of length $j$ is at most $2^j$.

Let $T(z)=1+zT(z)^m$ be the formal series with constant coefficient one. By Lagrange inversion its $k$th coefficient is $\binom{mk}{k}/((m-1)k+1)$. Thus $H=T+(m-1)zT'$. Differentiating the implicit equation gives
\[
 H=\frac{T}{m-(m-1)T},\qquad T=\frac{mH}{1+(m-1)H}.
\]
These identities also show that $F_m$ is algebraic as a formal power series. [Ira Gessel, *Lagrange inversion*, §3.3](https://arxiv.org/pdf/1609.05988#page=16)

Now take $x=1/3$, $t=x^L$, and $s=tT(t^m)$. Then $s=t(1+s^m)$. Its reciprocal $y=1/s$ is a root of
\[
 p(Y)= Y^m-3^L Y^{m-1}+1.
\]
This monic integer polynomial is irreducible. On the complex unit circle the term $-3^L Y^{m-1}$ strictly dominates $Y^m+1$. Rouché's theorem puts exactly $m-1$ roots inside the unit disk, counted with multiplicity, and none on its boundary. A proper monic factorization over the integers would have one positive-degree factor with every root strictly inside the disk. Its constant coefficient would have absolute value less than one, contradicting that the two integer constant coefficients multiply to one. Gauss's lemma gives the assertion over $\mathbb Q$.

Finally, $T$ and $H$ are related by an invertible rational fractional linear transformation, and $s,y,F_m(1/3)$ are obtained from them by rational scalings, translations and reciprocals. Every relevant denominator is nonzero because the power series values are finite and positive. Thus $\mathbb Q(F_m(1/3))=\mathbb Q(y)$ has degree $m$. For instance the cubic case gives
\[
 78731 F^3+708579 F^2+1594296 F-27=0.
\]
The [exact verification](higher-degrees.py) checks the balanced-word counts independently through thirteen blocks and the specialized polynomial degrees two through eight, including the displayed cubic. The general-degree proof above is in prose.

