# Sharp recovery of integer linear-fractional CDFs from one evaluation

Eckhard asks how accurately a simulation must approximate a rational cumulative distribution function to recover integer coefficients. There is an exact answer in degree at most one in both numerator and denominator when the CDF has endpoint values 0 and 1. The real-data calculation below applies to a uniform approximation with a known error bound. [Original question, CC BY-SA 3.0](https://mathoverflow.net/questions/140228)

Write the CDF on the unit interval as \((a+bx)/(1+dx)\) with integer coefficients and a denominator that never vanishes there. At zero we get \(a=0\). At one we get \(b=d+1\). If \(d\le-1\), the denominator vanishes at \(-1/d\in(0,1]\). Consequently the models are exactly

\[
F_k(x)=\frac{(k+1)x}{1+kx},\qquad k=0,1,2,\ldots.
\]

Every such function increases continuously from zero to one. Its odds are \((k+1)x/(1-x)\), a special case of the proportional odds transformation. [Marshall and Olkin, *Biometrika* (1997)](https://doi.org/10.1093/biomet/84.3.641)

Suppose the denominator coefficient satisfies \(0\le k\le H\), where \(H\ge1\). Define

\[
x_* = \frac1{1+\sqrt{H(H+1)}},\qquad
d_H=\frac1{(\sqrt H+\sqrt{H+1})^2}.
\]

**A single evaluation determines the coefficients whenever the uniform error is strictly below \(d_H/2\).** Evaluate the approximation at \(x_*\) and select the closest member of the increasing list \(F_0(x_*),\ldots,F_H(x_*)\). Binary search locates the two surrounding candidates in \(O(\log(H+1))\) comparisons. If the observed value is outside the list, use the nearest endpoint.

Indeed, the adjacent gap

\[
F_{k+1}(x)-F_k(x)=
\frac{x(1-x)}{(1+kx)(1+(k+1)x)}
\]

decreases with \(k\) at each site. The smallest adjacent gap is thus the last one. Put \(u=\sqrt H\), \(v=\sqrt{H+1}\). The identity

\[
(1+(H-1)x)(1+Hx)-(u+v)^2x(1-x)=(1-x-uvx)^2
\]

shows that the last gap is at most \(d_H\), with equality precisely at \(x_*\). At that site, **every two distinct candidates differ by at least \(d_H\)**.

**The boundary is sharp even if the estimator observes the entire approximating function.** The midpoint \(g=(F_{H-1}+F_H)/2\) is itself a continuous increasing CDF with the same endpoints. It lies within uniform distance \(d_H/2\) of both models. The exact deterministic recovery condition for this model class is therefore \(2\varepsilon<d_H\).

For an empirical CDF from \(s\) independent samples, the evaluation requires only the count of observations at or below \(x_*\). Hoeffding’s inequality for that binomial count bounds the probability of a decoding error by \(2\exp(-s d_H^2/2)\). Thus \(s\ge 2\log(2/\alpha)/d_H^2\) suffices for error probability at most \(\alpha\). This is a sampling upper bound. The precise deterministic cutoff above concerns bounded uniform error. The original author's type-\((4,3)\) example has more coefficients.

The Lean companion uses \(N=H-1\). It proves the coefficient classification, the maximizing site, separation for every pair, the one-observation uniqueness criterion, and the if-and-only-if recovery threshold. [Lean source](Sharp.lean)
