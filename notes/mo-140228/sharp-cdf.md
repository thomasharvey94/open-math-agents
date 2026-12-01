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

## How many independent samples?

For an empirical CDF from \(s\) independent samples, the evaluation requires only the count of observations at or below \(x_*\). Hoeffding’s inequality for that binomial count bounds the probability of a decoding error by \(2\exp(-s d_H^2/2)\). Thus \(s\ge 2\log(2/\alpha)/d_H^2\) suffices for error probability at most \(\alpha\).

There is a matching dependence on both coefficient height and confidence, even for an estimator that uses all the raw samples. Compare the final two models. In the coordinate \(u=F_{H-1}(x)\), the first observation is uniform and the second has CDF \((H+1)u/(H+u)\). The square root of its density and its integral are

\[
w(u)=\frac{\sqrt{H(H+1)}}{H+u},\qquad
\rho_H=\sqrt{H(H+1)}\log(1+1/H).
\]

The corresponding integral for \(s\) observations is \(\rho_H^s\) by independence. For a test selecting the second model on an event \(E\), Cauchy–Schwarz bounds its integral over \(E\) by \(\sqrt{P(E)Q(E)}\), and over the complement by \(\sqrt{P(E^c)Q(E^c)}\). If both decision errors are at most \(\alpha\), each square root is at most \(\sqrt\alpha\). Hence \(\rho_H^{2s}\le4\alpha\). For \(0<\alpha<1/4\) this requires

\[
s\ge\frac{\log(1/(4\alpha))}{-2\log\rho_H}.
\]

Indeed, with \(t=\tfrac12\log(1+1/H)\), one has \(\rho_H=t/\sinh t\), so \(-2\log\rho_H\sim 1/(12H^2)\). Also \(d_H\sim1/(4H)\). These bounds give the order \(H^2\log(1/\alpha)\) as \(H\) grows and the target error decreases. For instance, at 5% error and \(H=10\), every estimator needs at least 2,127 raw observations by this bound, and 13,000 observations suffice for the one-site count estimator. The numerical bounds leave room between necessity and sufficiency. [Lean probability bounds](Sampling.lean)

## An example with numerator degree four and denominator degree three

The original numerical example has type \((4,3)\). A family with those **exact, reduced degrees** gives the same obstruction. For \(0\le k\le H\), set

\[
G_k(x) =
\frac{(k+1)x+(k+2)x^3+(2k+1)x^4}
{1+(2k+1)x+x^2+(2k+1)x^3}
=\tfrac12\left(F_k\!\left(\frac{2x}{1+x}\right)+\frac{2x^3}{1+x^2}\right).
\]

Both terms in the average increase continuously from zero to one. Write the denominator as \(LT\), where \(L=1+(2k+1)x\), \(T=1+x^2\). The numerator equals \((k+1)xT+x^3L\). At the root of \(L\) its first summand is nonzero. At either root of \(T\) its second summand is nonzero. Thus no factors cancel, and all coefficients are integers.

The common background cancels when subtracting two models. The change of variable \(x\mapsto2x/(1+x)\) maps the unit interval onto itself, so every pairwise uniform distance is exactly half the distance for the corresponding \(F_k\). The new best evaluation site is \(1/(1+2\sqrt{H(H+1)})\), and the sharp uniform error threshold is \(d_H/4\). This provides an explicit family of integer examples of type \((4,3)\) with arbitrarily small separation and shows why the degrees alone cannot determine a reliable coefficient-recovery tolerance. The conclusion for a particular simulation still depends on its coefficients. [Lean type-(4,3) construction](Degree43.lean)

The Lean companion uses \(N=H-1\). It proves the coefficient classification, the maximizing site, separation for every pair, the one-observation uniqueness criterion, and the if-and-only-if recovery threshold. [Lean source](Sharp.lean)
