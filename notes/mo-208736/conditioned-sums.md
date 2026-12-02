# How small can the sum be with exponentially high probability?

Thomas Leblé asks whether simultaneously bounding all sufficiently large subset sums improves the order of the total sum at confidence \(1-e^{-n}\). With independent uniform coordinates conditioned on those constraints, the answer is **no below the true deterministic maximum**. For each power profile in the question this maximum is exactly the smaller of the cube bound and the full-set bound. An example with many proper subset constraints also shows that ordinary Gaussian fluctuations can survive. [Original question and comments](https://mathoverflow.net/questions/208736/improving-concentration-estimates-by-controlling-sums-on-subsets) (TLeble, CC BY-SA 3.0).

## Exact maximum

Let \(1\le k_0\le n\) and \(f(k)>0\) on this integer interval. Write \(K\) for the part of the cube \([-1,1]^n\) on which every subset \(J\) of size at least \(k_0\) satisfies \(|\sum_{i\in J}x_i|\le f(|J|)\). The original product law has constant density on the cube. Its conditional law on \(K\) is normalized Lebesgue measure there. Define

$$
c=\min\left(1,\min_{k_0\le k\le n} f(k)/k\right),\qquad M=nc.
$$

Then \(K\) contains \([-c,c]^n\) and has positive volume. For any admissible \(k\), sum the upper subset constraint over the \(n\) cyclic translates of one \(k\)-element set. Every coordinate occurs \(k\) times, so \(k\sum_i x_i\le nf(k)\). The cube also gives \(\sum_i x_i\le n\). The constant vector \((c,\ldots,c)\) attains equality in the resulting bound \(S_n\le M\). By reflection, the range of \(S_n\) is exactly \([-M,M]\), since \(K\) is convex.

## Probability of a large sum

For every \(0\le t\le1\),

$$
\mathbb P(S_n\ge tM\mid K)\ \ge\ \tfrac12(1-t)^n.
$$

Choose a maximizer \(v\) and put \(A=K\cap\{S_n\ge0\}\). Symmetry gives \(2|A|\ge|K|\). Convexity places \((1-t)A+tv\) in \(K\cap\{S_n\ge tM\}\), and its volume is \((1-t)^n|A|\). The same argument works for any finite-dimensional centrally symmetric convex body and any linear functional. The dimension exponent and prefactor are sharp for this class: for the double cone \(\{(s,y): |s|+\|y\|\le1\}\), slicing perpendicular to \(s\) gives equality. This sharpness concerns the class of convex bodies.

Allow \(k_0\) and \(f\) to vary arbitrarily with \(n\). If \(t_n\ge0\) tends to zero, taking logarithms of the finite bound gives

$$
\lim_{n\to\infty}\frac1n\log\mathbb P(S_n\ge t_nM_n\mid K_n)=0.
$$

In particular an \(o(M_n)\) cutoff cannot give \(e^{-\gamma n}\) upper tails for any fixed \(\gamma>0\). The same conclusion holds for a strict or two-sided tail: bound that tail below by the one-sided event at a slightly larger positive fraction, still tending to zero. For the profiles asked about, with \(0<\alpha<1\), the ratio \(f(k)/k\) decreases in \(k\). Thus

| Profile | Exact maximum \(M_n\) |
| --- | --- |
| \(k^{1-\alpha}\) | \(n^{1-\alpha}\) |
| \((nk)^\alpha\) | \(\min(n,n^{2\alpha})\) |

For the second profile with \(\alpha\ge1/2\), the cube already implies every constraint. The nontrivial sublinear cutoff occurs for \(\alpha<1/2\).

## Ordinary Gaussian fluctuations can survive

Take the first profile with \(0<\alpha<1/2\). Choose \(0<\delta<1-\alpha\), \(m=\lfloor n^\delta\rfloor\) and \(k_0=n-m\), for large \(n\). This choice imposes constraints on all sets obtained by deleting up to \(m\) coordinates. Each deleted coordinate has absolute value at most one. Hence on the cube the inequality \(|S_n|\le b_n=(n-m)^{1-\alpha}-m\) implies all the constraints. Since \(b_n\sim n^{1-\alpha}\) and the original variance is \(n/3\), Chebyshev gives

$$
\mathbb P(K_n^c)\le \frac{n}{3b_n^2}=O(n^{2\alpha-1})\longrightarrow0.
$$

For any event \(B\), total probability writes its original probability as a mixture of its probabilities conditional on \(K_n\) and \(K_n^c\). Thus \(|\mathbb P(B\mid K_n)-\mathbb P(B)|\le\mathbb P(K_n^c)\), uniformly in \(B\). The ordinary i.i.d. central limit theorem now gives the same standard Gaussian limit for \(S_n/\sqrt{n/3}\) under the conditioned laws. Different choices of the profile or the lowest tested cardinality can constrain the central scale more strongly.

## Verification

The project statement and proof check the conditioned finite-product model, exact maximum, finite one-sided tail inequality, logarithmic limit and general power-profile formula. The standalone file also states the convex-body version for additive Haar measure. The central-limit example uses the elementary deletion estimate, Chebyshev's inequality and the usual independent central limit theorem.
