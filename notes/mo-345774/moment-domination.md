# Sharp second- and fourth-moment comparison for independent Hilbert-space sums

Iv Yar asks which Banach spaces and exponents admit moment comparison under domination of the aggregate marginal laws away from zero. For every nonzero real or complex Hilbert space the best constants at exponents \(2\) and \(4\) are respectively **1 and 4**. With exactly \(n\ge1\) summands on the dominated side, the best fourth-moment constant improves to \(4-3/n\). These results cover finite families, and extend to infinite sums by convergence in the relevant moment norm. [Original question](https://mathoverflow.net/questions/345774/distribution-domination-for-sums-of-independent-random-variables-in-banach-space) (Iv Yar, CC BY-SA 4.0).

### How independence controls the fourth moment

Let \(X_i\) be independent centered vectors of finite fourth moment. Write \(S=\sum_iX_i\), \(v_i=\mathbb E\|X_i\|^2\), \(V=\sum_i v_i\), and \(A=\sum_i\mathbb E\|X_i\|^4\). Independence and centering give \(\mathbb E\|S\|^2=V\). Squaring \(\|S\|^2=\sum_i\|X_i\|^2+2\sum_{i<j}\operatorname{Re}\langle X_i,X_j\rangle\) gives

$$
\mathbb E\|S\|^4
=A+2\sum_{i<j}v_i v_j+
4\sum_{i<j}\mathbb E(\operatorname{Re}\langle X_i,X_j\rangle)^2 .
$$

Every omitted cross term has an index occurring linearly exactly once, and conditioning on all other vectors makes its expectation zero. Cauchy–Schwarz and independence bound the last summand for each pair by \(v_i v_j\). Hence

$$
\max(A,V^2)\ \le\ \mathbb E\|S\|^4\ \le\
A+3\left(V^2-\sum_i v_i^2\right)
\ \le\ A+3(1-1/n)V^2 .
$$

The lower bound by \(A\) follows from the displayed identity, and the bound by \(V^2\) follows from Jensen. On the real line the middle upper bound is an equality, including for nonsymmetric summands.

### Apply the distribution hypothesis

Integrating \(\|x\|^2\) and \(\|x\|^4\) against the two aggregate marginal measures gives \(V_X\le V_Y\) and \(A_X\le A_Y\). Both integrands vanish at zero. Substituting into the preceding estimates gives

$$
\mathbb E\|S_X\|^2\le\mathbb E\|S_Y\|^2,\qquad
\mathbb E\|S_X\|^4\le (4-3/n)\mathbb E\|S_Y\|^4.
$$

For infinite sequences, an argument using the aggregate bounds for the full families applies even when matching prefixes do not satisfy distribution domination. If both sums converge in \(L^4\), the lower estimates for \(Y\)'s finite partial sums pass to the full \(A_Y,V_Y\) by monotone convergence. Every finite \(X\) prefix is bounded by those same totals, and passage to the \(L^4\) limit yields the factor 4. The second-moment case works with \(L^2\) convergence.

### Equality for each finite \(n\)

It suffices to use a single real line. Let \(Y_1\) be uniform on \(\{-1,1\}\), with all other \(Y_i=0\). Take \(n\) independent \(X_i\) of law

$$
\mathbb P(X_i=1)=\mathbb P(X_i=-1)=1/(2n),\qquad
\mathbb P(X_i=0)=1-1/n .
$$

The aggregate laws agree exactly away from zero: both put mass \(1/2\) at each sign. Here \(v_i=1/n\), \(A_X=V_X=1\), and the scalar identity gives \(\mathbb E|S_X|^4=4-3/n\), against \(\mathbb E|S_Y|^4=1\). The second moments agree too. Letting \(n\) increase proves sharpness of the uniform constant 4.

These moment comparisons belong to the classical setting of Rosenthal inequalities. In particular, Ibragimov and Sharakhmetov give the corresponding sharp scalar Rosenthal constants for independent symmetric variables; their Poisson-difference expression at exponent four has fourth moment 4. The calculation above applies this fourth-moment mechanism directly to Yar's aggregate-domination formulation, including nonsymmetric centered summands. [Ibragimov and Sharakhmetov, *On an Exact Constant for the Rosenthal Inequality*](https://doi.org/10.1137/S0040585X97976155).

The project Lean proof covers independent real families on arbitrary probability spaces, domination of their actual aggregate laws restricted off zero, the exact scalar fourth-moment identity, and the uniform second- and fourth-moment comparisons. The Hilbert-space extension, improved finite-\(n\) factor, and matching extremizers are proved above. The full Banach-space and exponent classification remains open here.
