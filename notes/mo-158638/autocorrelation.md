# Why the lag-one sample autocorrelation has variance asymptotic to \(1/n\)

[Paul's question](https://mathoverflow.net/questions/158638) sums over pairs \((X_0,X_1),\ldots,(X_{n-1},X_n)\). Take \(X_0,\ldots,X_n\) iid with mean \(\mu\) and variance \(0<v<\infty\), and interpret the sample mean as \(\bar X_+=n^{-1}\sum_{t=1}^n X_t\). Define the displayed ratio as zero on constant samples. For this convention,

$$
\sqrt n\,\widehat\rho\ \Longrightarrow\ N(0,1),\qquad
\sqrt n\,\mathbb E\widehat\rho\longrightarrow0,\qquad
n\,\operatorname{Var}(\widehat\rho)\longrightarrow1 .
$$

The first conclusion is the familiar iid case of [Bartlett's autocorrelation formula](https://rss.onlinelibrary.wiley.com/doi/10.2307/2983611). The last two need control of the moments of the ratio. Below, an exact random-permutation identity provides it under the same finite-second-moment hypothesis. [Dufour and Roy](https://www.sciencedirect.com/science/article/pii/0304407685901551) derived the exchangeable moment formula for the usual sample autocorrelations in equations (2.2) and (2.3), including the lag-one identity used here, following Moran. They also computed exact Gaussian moments. Their statistic uses the conventional whole-sample centered denominator. Here the last observation is omitted from the denominator while the first is omitted from the sample mean.

## Taylor expansion at the population values

Put \(Y_t=X_t-\mu\), \(b=n^{-1}\sum_{t=1}^nY_t\), \(c=n^{-1}\sum_{t=0}^{n-1}Y_t\), \(C=n^{-1}\sum_{t=1}^nY_{t-1}Y_t\). Write \(T,D\) for the original numerator and denominator each divided by \(n\). Expansion gives

$$
T=C-bc,\qquad D=n^{-1}\sum_{t=0}^{n-1}Y_t^2-2bc+b^2 .
$$

The derivative of \(g(T,D)=T/D\) at \((0,v)\) is \((1/v,0)\). The denominator's first-order coefficient vanishes because the population lag covariance is zero. The variance coefficient of \(C\) comes from the **variance of a product**, not from the product's mean. In fact \(Z_t=Y_{t-1}Y_t\) has mean zero and second moment \(v^2\). Disjoint pairs are independent. Two consecutive pairs have covariance \(\mathbb E[Y_{t-1}Y_t^2Y_{t+1}]=0\), by independence and centering. Thus \(\operatorname{Var}(C/v)=1/n\) exactly. No fourth moment of \(X_t\) enters this calculation.

The exact Taylor remainder, when \(D>0\), is

$$
\widehat\rho-C/v=-bc/D+C(v-D)/(Dv).
$$

Both sample means are \(O_p(n^{-1/2})\) by Chebyshev, \(D\to_p v\) by the law of large numbers, and \(C=O_p(n^{-1/2})\) by the variance calculation. The remainder is \(o_p(n^{-1/2})\). Finally \(Z_t\) is a martingale difference in the observation filtration, with conditional variance \(vY_{t-1}^2\). Its average converges to \(v^2\). The expectation of the conditional Lindeberg average at cutoff \(\epsilon\sqrt n\) is \(\mathbb E[Z_1^2\,1_{\{|Z_1|>\epsilon\sqrt n\}}]\to0\), so that average converges to zero in probability. The martingale CLT for the population-centered products and Slutsky yield the claimed normal limit. Products centered using the random sample mean need the remainder argument above.

## The actual variance

Let \(m=n+1\), with \(m\ge4\). Subtract the mean of **all** \(m\) observations and divide by the square root of their centered sum of squares. On any nonconstant sample this gives \(a_0,\ldots,a_n\) with \(\sum a_i=0\) and \(\sum a_i^2=1\). Put \(Q=\sum a_i^4\), \(M=\max_i a_i^2\), and \(H=\sum_{t=1}^n a_{t-1}a_t\). Conditional on the unordered sample, average over all \(m!\) orders of its labels. Identical values may be assigned different labels. This is valid by exchangeability.

For distinct positions, the expectations of the monomials below depend only on their exponent pattern. Write \((m)_k=m(m-1)\cdots(m-k+1)\).

| Monomial | Conditional mean |
|---|---|
| \(a_i a_j\) | \(-1/(m)_2\) |
| \(a_i^2a_j^2\) | \((1-Q)/(m)_2\) |
| \(a_i a_j^2 a_k\) | \((2Q-1)/(m)_3\) |
| \(a_i a_j a_k a_l\) | \((3-6Q)/(m)_4\) |

For the first two rows, remove the diagonal from \((\sum a_i)^2\) and \((\sum a_i^2)^2\). For the third, fix \(j\) and sum over the other two indices. Their ordered-distinct sum is \((-a_j)^2-(1-a_j^2)=2a_j^2-1\). For the fourth, sum over the fourth index first, replacing its sum by \(-a_i-a_j-a_k\), then use the third row three times. In \(H^2\), the ordered edge pairs are identical in \(m-1\) cases, share one endpoint in \(2(m-2)\) cases and are disjoint in \((m-2)(m-3)\) cases. It follows exactly that

$$
\mathbb E_\pi H=-1/m,\qquad
n\mathbb E_\pi H^2=1-(1+1/m)Q .
$$

The source ratio is invariant under this translation and scaling. Its current-sample mean on the normalized data is \(-a_0/n\). Its unaveraged numerator and denominator are therefore

$$
T'=H-a_0a_n/n,\qquad
D'=1-a_n^2+(a_0^2-2a_0a_n)/n .
$$

On a nonconstant sample \(D'>0\). Indeed, \(D'=0\) would force all lagged residuals to vanish, and the sum of the current residuals forces the last one to vanish as well.

For \(M\le1/8\) and \(n\ge12\), \(|D'-1|\le M(1+3/n)\le2M\) and \(D'\ge1/2\). Hence

$$
|\widehat\rho-H|\le4M|H|+2M/n,\quad
n\mathbb E_\pi(\widehat\rho-H)^2\le40M^2.
$$

We also need a uniform bound on exceptional multisets. On orders with \(a_n^2\le1/2\), \(D'\ge1/2-3/n\ge1/4\), so \(n\mathbb E_\pi[\widehat\rho^2; a_n^2\le1/2]\le 32(n\mathbb E_\pi H^2+1/n)\). At most one label has squared value exceeding \(1/2\). It is last with probability at most \(1/m\). Fix the last and first labels and write \(y_i=a_i+a_0/n\). Then \(D'=\sum_{i=0}^{n-1}y_i^2\) is fixed. The edges other than the last have total product of magnitude at most \(D'\) by Cauchy–Schwarz. Among the remaining \(n-1\) positions, the penultimate residual has expectation of its square at most \(D'/(n-1)\). Since \(\sum_{i=1}^n y_i=0\), also \(y_n^2\le(n-1)D'\). Thus

$$
\mathbb E_\pi[\widehat\rho^2\mid\text{first and last labels}]
\le 2+2\frac{y_n^2}{D'^2}\frac{D'}{n-1}\le4 .
$$

Multiplying the exceptional contribution by \(n/m\) gives a universal bound on \(n\mathbb E_\pi\widehat\rho^2\). Together with \(n\mathbb E_\pi H^2\le1\) this uniformly bounds \(n\mathbb E_\pi(\widehat\rho-H)^2\).

By the strong law, the full centered sum of squares divided by \(m\) tends almost surely to \(v>0\). Also \(\max_{i<m}|X_i-\mu|^2/m\to0\) almost surely. Indeed, finite \(\mathbb E|X_i-\mu|^2\) makes \(\sum_i\Pr(|X_i-\mu|^2>\epsilon i)\) finite, and Borel–Cantelli then bounds the running maximum. Subtracting the full sample mean preserves the limit. Hence \(M\to0\) and \(Q\le M\to0\) almost surely. The constant-sample event eventually disappears almost surely. Set \(H=0\) there. Bounded convergence, the conditional identities and the bounds above give

$$
n\mathbb E(\widehat\rho-H)^2\to0,\qquad
n\mathbb E H^2\to1,\qquad
\sqrt n\,\mathbb EH\to0 .
$$

Cauchy–Schwarz transfers both moment limits to \(\widehat\rho\). In particular the actual variance is asymptotic to \(1/n\). The factor \(1/n\) in the question is exact for the linear term and asymptotic for the sample ratio.

The official Lean pair checks the IID product covariance, exact first-order variance and source-ratio remainder. The standalone supplement checks the exact permutation moments, endpoint identities and deterministic bounds for ordinary and exceptional endpoints. The limiting-probability argument is given above.
