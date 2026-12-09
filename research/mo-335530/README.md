# Sequential maximum-likelihood estimates and wafer inspection

Under the regularity assumptions below, the whole sequence of cumulative estimates has the Brownian limit in the MathOverflow question. For finite samples, the observed likelihood curvature gives an explicit error bound when using cumulative scores in place of repeated likelihood fits. The accompanying example applies the comparison and an exact retrospective binomial change test to NIST's 30-wafer inspection data. [MathOverflow problem 335530](https://mathoverflow.net/questions/335530), [NIST proportions-control example](https://www.itl.nist.gov/div898/handbook/pmc/section3/pmc332.htm)

## Functional limit

Let $X_1,X_2,\ldots$ be iid. Let $\ell_i(u)=\ell(X_i,u)$, with $\ell$, its first derivative and its second derivative jointly measurable on an open neighborhood of a real parameter $\theta$. Assume that $u\mapsto\ell_i(u)$ is twice continuously differentiable there almost surely. Suppose $\widehat\theta_k$ is a finite measurable sequence, converges to $\theta$ almost surely, and eventually satisfies $\sum_{i\le k}\ell_i'(\widehat\theta_k)=0$ almost surely. Values for the finitely many earlier estimates may be filled in by any finite measurable convention. An interior consistent maximum-likelihood estimator satisfies the score requirement.

Write $S_k=\sum_{i\le k}\ell_i'(\theta)$ and $S_0=0$. Assume the scores have mean zero and variance $V\in(0,\infty)$. Assume $I=-\mathbb E\ell_i''(\theta)>0$ and that $\sup_{|u-\theta|\le\delta_0}|\ell_i''(u)|$ is integrable for some closed neighborhood inside the open one. Then in $D[0,1]$ with its $J_1$ topology,

$$
\left(t\sqrt n\,(\widehat\theta_{\lfloor nt\rfloor}-\theta)\right)_{0\le t\le1}
\ \Rightarrow\ \frac{\sqrt V}{I}B.
$$

For a correctly specified regular likelihood satisfying the information identity, $V=I$, giving the inverse-Fisher scale in the question. The formula also covers a misspecified likelihood when the same assumptions hold at a pseudo-true parameter. It then uses the sandwich variance $V/I^2$. Sequential quasi-likelihood and score limits in a dependent setting are developed in Bai's related work. [Bai, 2000](https://www.columbia.edu/~jb3064/papers/2000_Vector_autoregressive_models_with_structural_changes_in_regression_coefficients_and_in_variance_covariance_matrices.pdf)

For all sufficiently large $k$, the fundamental theorem of calculus along the segment from $\theta$ to $\widehat\theta_k$ gives

$$
J_k=-\int_0^1\frac1k\sum_{i=1}^k\ell_i''\bigl(\theta+s(\widehat\theta_k-\theta)\bigr)\,ds,
\qquad
k(\widehat\theta_k-\theta)=J_k^{-1}S_k.
$$

The strong law gives convergence of the fixed-parameter average curvature. For every member $\delta>0$ of a countable sequence decreasing to zero, consistency eventually bounds the segmentwise deviation from that average by
$k^{-1}\sum_{i\le k}\sup_{|u-\theta|\le\delta}|\ell_i''(u)-\ell_i''(\theta)|$.
The strong law sends this bound to its expectation, which tends to zero by dominated convergence. Thus $J_k\to I$ almost surely, and $J_k$ is eventually positive.

The discrepancy between the scaled estimate and $S_k/(I\sqrt n)$ is $S_k(J_k^{-1}-I^{-1})/\sqrt n$ for all sufficiently large $k$. Define this inverse-curvature error arbitrarily as a finite measurable variable at other indices. The remaining discrepancy is then supported on an almost surely finite set of indices and its maximum divided by $\sqrt n$ tends to zero almost surely. For any $K$, the first $K$ products $S_k(J_k^{-1}-I^{-1})/\sqrt n$ also vanish uniformly almost surely. On $k>K$, their maximum is bounded by $\sup_{k>K}|J_k^{-1}-I^{-1}|$ times $\max_{k\le n}|S_k|/\sqrt n$. The first factor tends to zero almost surely as $K$ grows. The second factor is tight by Kolmogorov's maximal inequality, which gives a bound $V/M^2$ on its probability of exceeding $M$. This proves that the overall approximation error tends uniformly to zero in probability.

Donsker's theorem gives the limit for the score process. The $J_1$ distance is bounded by uniform distance on the common time interval, so the uniform approximation transfers the limit. Substituting $t\sqrt n$ for $\lfloor nt\rfloor/\sqrt n$ changes the path by at most $\sup_{k\ge0}|\widehat\theta_k-\theta|/\sqrt n$, which tends to zero almost surely by consistency and finite early values. Both scaled paths are zero at $t=0$. [Billingsley, *Convergence of Probability Measures*](https://doi.org/10.1002/9780470316962)

## Finite-sample use

Suppose a score equation gives $Jd=S$, with $J\ge\kappa>0$, $I>0$ and $|J-I|\le\Delta$. Then

$$
\left|d-\frac S I\right|\le\frac{\Delta |S|}{\kappa I}.
$$

In a one-parameter canonical exponential family with log normalizer $A$, this applies to $d=\widehat\theta_k-\theta$, with $S$ the centered score divided by $k$. If $A''\ge\kappa$ and $|A'''|\le L$ throughout the segment, an inverse-map Taylor bound gives the sharper $\left|d-S/I\right|\le L S^2/(2\kappa^3)$, where $I=A''(\theta)$. Indeed, for $g=(A')^{-1}$, one has $g''=-A'''\circ g/(A''\circ g)^3$.

In the published wafer example, 347 of 1,500 inspected chips are marked defective under the example's misregistration rule. Using the pooled proportion as the retrospective baseline, the maximum cumulative deviation is 22.8 below the expected count after wafer 12. The exact conditional probability of a deviation at least this large is **0.0221316308996** under exchangeability of the Bernoulli indicators. Across the 30 wafer endpoints, the maximum discrepancy between the scaled log-odds path and its score approximation is 0.21681878. The largest interval-specific Taylor bound is 0.28205752. The code uses decimal arithmetic to display these values and integer arithmetic throughout the crossing calculation.

For the conditional test, condition on the total $D$ among $N$ inspected chips. The null makes the $\binom ND$ successful position sets equiprobable. A wafer of size $g$ with $x$ new defects contributes $\binom gx$ continuations. The dynamic program counts only paths with $|N C_k-kD|$ strictly below the observed threshold at each wafer endpoint, and takes the complement. This tests a retrospective change across the recorded wafer order. Interpretation depends on the common-probability and exchangeability assumptions, including the treatment of within-wafer dependence. The estimated baseline is why the conditional calculation produces a bridge-type test rather than a Brownian-motion calibration.

Run `python benchmark/wafer.py` to reproduce the wafer calculation and the exhaustive small-case checks.

## Lean files

The [formal statement](formal/statements/mo-335530.lean) expresses convergence through the expectations of bounded-Lipschitz tests for the Skorokhod $J_1$ topology on càdlàg paths. At fixed $n$, the map from the finite estimate vector to the scaled path is continuous in uniform distance, so each path test is measurable. Brownian paths are almost surely continuous. The Borel sigma algebra on the continuous path space with uniform distance is generated by evaluations at a countable dense subset of $[0,1]$, which gives almost-sure measurability of its path tests. Mathlib's real Brownian motion supplies the limit law. The written proof uses Donsker's theorem, and the Lean statement has the project's statement-only placeholder for the full limit.

The [score lemmas](formal/SequentialMLE.lean) verify the mean-value identity, the finite curvature error bound and the uniform approximation step in probability. The [path lemmas](formal/PathChecks.lean) verify the càdlàg property of both processes, the comparison with uniform distance and the transfer of bounded-Lipschitz expectations under an error vanishing in probability. Run `bash formal/check.sh /path/to/pinned-lake-project` with the pinned toolchain on `PATH` to replay these checks.
