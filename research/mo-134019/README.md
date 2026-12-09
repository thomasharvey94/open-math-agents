# Numerical integration when the quadratic matrix is singular

The question seeks a practical way to evaluate

\[
I(A,b)=\int_{\mathbb R^n} \exp\left(-\tfrac12 x^{\mathsf T}Ax+b^{\mathsf T}x-\|x\|_1\right)\,dx
\]

for dimension 80–150, including examples where \(A\) has deficient rank. The method below produces a bounded Monte Carlo estimator using independent one-dimensional draws. It also tests whether the integral exists. It can be used to compute normalizing constants in models with a Gaussian quadratic term and an absolute-value penalty. The symmetric part of \(A\) suffices, and the result assumes it is positive semidefinite. [Original question](https://mathoverflow.net/questions/134019/numerical-multivariate-definite-integration)

## Finite-integral test

Solve the linear program

\[
\min_{c,\eta}\ \eta\quad\text{subject to}\quad -\eta\le b_i-(Ac)_i\le\eta\quad(1\le i\le n).
\]

The integral is finite exactly when the minimum is strictly below one. Equivalently, every nonzero \(v\in\ker A\) must satisfy \(|b^{\mathsf T}v|<\|v\|_1\). For the forward implication, \(b-Ac\) has every absolute coordinate strictly below one and \((Ac)^{\mathsf T}v=0\). For the converse, if \(b\) is outside the sum of the range of \(A\) and the open unit cube, separation gives a nonzero linear functional that annihilates the range. Its representing vector belongs to \(\ker A\), and its supremum on the open cube is its \(\ell^1\) norm.

If a nonzero null vector violates the strict inequality, choose its sign so \(b^{\mathsf T}v\ge\|v\|_1\). Translating by \(t v\), \(t\ge0\), leaves the quadratic unchanged. The triangle inequality shows that the exponential integrand never decreases under such translations. A small ball about the origin has a positive lower bound on the integrand. Its equally spaced translates are disjoint and have the same positive volume. The integral diverges even at equality.

## Importance sampling

Given a feasible \(c\), set \(s=b-Ac\) and define

\[
C(s)=\prod_{i=1}^n \frac{2}{1-s_i^2},\qquad
q_s(x)=\frac{\exp(s^{\mathsf T}x-\|x\|_1)}{C(s)}.
\]

Under \(q_s\), each coordinate is a difference of independent exponential variables, with rates \(1-s_i\) and \(1+s_i\). Completing the quadratic gives

\[
I(A,b)=Kp,\qquad K=e^{c^{\mathsf T}Ac/2}C(s),\qquad
p=\mathbb E_{q_s}\!\left[e^{-(X-c)^{\mathsf T}A(X-c)/2}\right].
\]

This uses one integral of a bounded positive weight even when the quadratic has no inverse. The normalizing factor is evaluated on the logarithmic scale. If \(A=B^{\mathsf T}B\) has a low-rank factor, calculating a weight requires one multiplication by \(B\). The linear program can also fit \(B^{\mathsf T}y\), then recover a compatible center by solving \(Bc\approx y\) in least squares. The residual \(b-Ac\) is checked directly. [Asymmetric Laplace construction from independent exponentials](https://www.mdpi.com/2227-7390/14/2/226)

## Numerical error and dimension

Average \(N\) independent weights to obtain \(\hat p\). Hoeffding's inequality gives a two-sided radius \(e=\sqrt{\log(2/\delta)/(2N)}\) at confidence \(1-\delta\). Clip the weight interval to \([0,1]\) and multiply its endpoints by \(K\). The absolute radius before clipping is \(Ke\). When \(\hat p>e\), the relative error of \(K\hat p\) is at most \(e/(\hat p-e)\) on the same event. Otherwise the result gives an absolute interval.

To plan a fixed sample budget for relative error \(\rho\), a known lower bound \(p_0>0\) on \(p\) gives the sufficient count \(N\ge\log(2/\delta)/(2\rho^2 p_0^2)\). Jensen's inequality gives the lower bound

\[
p_0=\exp\left[-\frac12\left(\|B(m-c)\|_2^2+\sum_i \sigma_i^2\,\|B_{:i}\|_2^2\right)\right],
\quad m_i=\frac1{1-s_i}-\frac1{1+s_i},\quad
\sigma_i^2=\frac1{(1-s_i)^2}+\frac1{(1+s_i)^2}.
\]

This lower bound can be conservative. The dependence on \(p_0\) matters in high dimension. For example, when \(A\) is the identity and \(b=c=0\), \(p\) is the \(n\)th power of the one-coordinate mean, approximately \(0.65568\). At \(n=120\), this gives \(p\) near \(10^{-22}\). Direct product integration handles that separable case. For general inputs the sampling guarantee covers statistical error in exact arithmetic. The Python linear program, matrix products, and confidence endpoints use floating point. Near the strict threshold of one, a verified residual calculation or a separating null vector is needed to certify the side of the boundary.

## Worked singular examples

Take \(B=(1,\ldots,1)/\sqrt n\), let \(c=2.5B^{\mathsf T}\), and form \(b=Ac+s\) with alternating tilts \(+0.85,-0.85\). In all three examples \(A\) has rank one and some \(|b_i|>1\). The linear program still finds a feasible center. The comparison value comes from independently integrating the characteristic function of \(B(X-c)\) against a standard Gaussian using one-dimensional quadrature.

| Dimension | Estimated \(p\), 80,000 draws | 95% interval | One-dimensional reference | Relative bound |
|---:|---:|---:|---:|---:|
| 80 | 0.1396925 | [0.1348909, 0.1444941] | 0.1389968 | 3.56% |
| 120 | 0.1383561 | [0.1335545, 0.1431577] | 0.1386979 | 3.60% |
| 150 | 0.1372061 | [0.1324045, 0.1420077] | 0.1385783 | 3.63% |

Tests also check the exact rank-zero integral and reject both a boundary case and a beyond-boundary case. The comparison deliberately uses a rank-one factor to make an independent reference tractable. Sample cost and relative precision can deteriorate for dense or strongly concentrated instances.

Run `python tilted_quadrature.py` and `python -m unittest discover -v` from this directory with NumPy and SciPy. The upstream-format sources are [the statement](statements/mo-134019.lean) and [the proof](proofs/mo-134019.lean). The local project checker verified the proof with Lean 4.33.1 and the pinned Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474. The statement awaits project translation review.
