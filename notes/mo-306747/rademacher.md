# Sudakov bounds for empirical \(L^1\) entropy

[Gradstudent's question](https://mathoverflow.net/questions/306747) compares a Rademacher average on specified points with an entropy averaged over newly sampled points. These designs must be matched. With a common fixed design, empirical \(L^1\) actually permits a universal, dimension-independent constant in place of the proposed \(1/\log n\) factor.

For a fixed \(n\)-point sample let \(T=\{(f(x_1),\ldots,f(x_n)):f\in\mathcal F\}\), \(d_1(s,t)=\|s-t\|_1/n\), and let \(R=\mathbb E_\epsilon\sup_{t\in T}|\,\sum_i\epsilon_i t_i\,|/n\). For each \(\alpha>0\),

$$
\alpha\sqrt{\frac{\log P(\alpha,T,d_1)}n}\ \le C R.
$$

Here \(P\) uses strictly greater than \(\alpha\) separation. Any internal covering number at radius \(\alpha\) is at most this packing number, by maximality. A change from strict to weak separation costs at most a constant factor in the radius. The inequality is homogeneous, and the right side uses the same coordinates as the left side.

## Why the literal sample comparison fails

Use the functions \(0\) and \(1_{\{1\}}\) on \(\{0,1\}\). On the all-zero design their Rademacher complexity is zero. Under a new iid fair-bit design the all-one sample has probability \(2^{-n}\) and the internal \(L^1\) covering number at radius \(1/2\) equals two there. Therefore the expected square root in the question is at least \(2^{-n}\sqrt{\log 2/n}>0\). This contradicts the displayed inequality for every positive proposed constant, even if \(n\ge2\) is fixed.

With a common random design \(X\), the fixed-design bound may first be applied conditionally on \(X\) and then averaged. In particular

$$
\sup_{\alpha>0}\alpha\,\mathbb E_X\sqrt{\log P(\alpha,T_X,d_1)/n}
\le \mathbb E_X\sup_{\alpha>0}\alpha\sqrt{\log P(\alpha,T_X,d_1)/n}
\le C\,\mathbb E_X R_X .
$$

Use a countable scale set or outer expectations if a function class raises measurability issues. Replacing the expectation by a supremum over all possible designs also fails with only a mean Rademacher complexity on the other side. For the same two functions on a uniform finite domain of size \(M\), supported at one exceptional point, \(\mathbb E_X R_X\le1/M\) by bounding the signed sum by the number of sample hits. The exceptional all-hit design has covering number two. Sending \(M\to\infty\) separates the two sides.

## Elementary deduction from Gaussian Sudakov

Write \(B=nR\), \(G=\mathbb E_g\sup_{t\in T}|\sum_i g_it_i|\). Gaussian Sudakov minoration in Euclidean distance and \(\|v\|_1\le\sqrt n\|v\|_2\) give

$$
\alpha\sqrt{n\log P(\alpha,T,d_1)}\le C G .
$$

Conditioning on the independent Gaussian magnitudes, the Gaussian signs are independent fair signs. The Rademacher contraction inequality gives \(G\le \mathbb E\max_i|g_i|\,B\le\sqrt{2\log(2n)}\,B\). For the contraction step, fix all signs except one. The average of the two suprema is an even convex function of that coordinate's multiplier, hence nondecreasing for positive multipliers. Repeat coordinatewise after dividing by the largest magnitude. The final bound on the expected maximum follows from \(\mathbb E e^{\lambda\max |g_i|}\le 2ne^{\lambda^2/2}\) and minimization over \(\lambda>0\). This elementary route already improves \(\log n\) to \(\sqrt{\log(2n)}\).

## Removing the dimension-dependent loss

The additional ingredient is [Bednorz and Latała, Theorem 1.1](https://annals.math.princeton.edu/2014/180-3/p08). They prove that a bounded Bernoulli process decomposes as \(T\subset A+D\), where \(\sup_{a\in A}\|a\|_1\le L B\) and the ordinary Gaussian width \(g(D)=\mathbb E\sup_{d\in D}\langle g,d\rangle\le L B\), for a universal \(L\). Apply the paper's one-sided definition to \(T\cup(-T)\) to obtain exactly \(B\). The other external probabilistic input is the classical Gaussian Sudakov minoration in the Euclidean metric.

Fix a finite \(\alpha\)-packing, put \(r=n\alpha\), \(H=LB\), and choose a decomposition \(t=a_t+d_t\) of each packing point. The following argument tracks all radii.

1. If \(H\le r/4\), the origin covers all \(a_t\) with a single radius-\(r/4\) ball. If \(H>r/4\), take a maximal \(r/4\)-separated set of the \(a_t\) in the ordinary \(\ell^1\) metric. The disjoint interiors of the radius-\(r/8\) balls around these centers fit inside the radius-\(H+r/8\) ball. Lebesgue volume scales as radius to the power \(n\), so the number \(K\) of centers is at most \((1+8H/r)^n\). The centers cover the \(a_t\). Since \(H/r>1/4\), \(\log(1+8H/r)\le8H/r\le32(H/r)^2\). Thus **in both regimes** \(\log K\le32n(H/r)^2\). For \(H=0\) the one-ball case applies.
2. Assign each \(t\) to a covering ball for \(a_t\). Within a cell, two distinct \(d_t\) differ by more than \(r/2\) in \(\ell^1\), hence by more than \(r/(2\sqrt n)\) in Euclidean distance. Gaussian Sudakov gives \(\log(\#\text{cell})\le4C_S n(H/r)^2\), using \(g(D)\le H\) and monotonicity of Gaussian width.
3. The total cardinality is at most \(K\) times the largest cell cardinality. Combining the bounds proves \(\log P\le(32+4C_S)n(LB/r)^2\), which yields the displayed result. The argument may be applied to a single finite packing, so no compactness assumption on the original evaluation image is necessary. Infinite widths give a vacuous upper bound. When width is finite the uniform bound on finite packings also bounds the full packing number.

The empirical \(L^\infty\) metric gives a different answer. On \(n\) distinct sample points use the \(n\) individual coordinate indicators. Their empirical absolute Rademacher complexity is exactly \(1/n\) for every sign vector. The distinct evaluation vectors have sup distance one, so the internal covering number at radius \(1/2\) equals \(n\). The proposed lower bound is then of order \(\sqrt{\log n/n}\), which exceeds \(1/n\) by an unbounded factor, even after division by \(\log n\).

The official Lean pair checks the fixed-design and supremum-metric counterexamples. The standalone entropy supplement checks the all-scale deduction given the two stated probabilistic hypotheses. A second standalone file checks the deterministic Rademacher multiplier contraction used by the elementary Gaussian comparison.
