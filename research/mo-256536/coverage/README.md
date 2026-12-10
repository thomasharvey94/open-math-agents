# Confidence intervals from the mean and variance of noisy logistic readings

A calibration lab has independent readings with a common location, logistic fluctuations and independent zero-mean Gaussian measurement noise. At 95% and 99% confidence, the usual two-sided Student interval gives at least the requested coverage, for every sample size $n\ge2$. It uses only $n$, the sample mean $\bar x$ and the sample variance $v$ computed with divisor $n-1$. On the original twelve readings the 95% interval is **[1.099159, 2.270841]** and the 99% interval is **[0.858320, 2.511680]**, with endpoints rounded to six decimals. [Dallatorre's question and data](https://mathoverflow.net/questions/256536)

Take $c$ to be the $1-\alpha/2$ quantile of Student's distribution with $n-1$ degrees of freedom. The interval is $[\bar x-c\sqrt{v/n},\bar x+c\sqrt{v/n}]$. For these data $\bar x=337/200$, $v=93519/110000$, and the critical values at probabilities 0.975 and 0.995 are about 2.200985 and 3.105807, respectively.

## Why the coverage guarantee holds

Stefanski proved that a standard logistic variable has the law of $\sqrt{V}Z$ for a positive random variance $V$ independent of a standard normal $Z$. Thus a logistic reading of location $u$ and scale $s>0$ with independent Gaussian noise of variance $\tau^2$ is, conditional on $V$, normal with mean $u$ and variance $s^2V+\tau^2$. Distinct independent readings have this representation with independently drawn latent variances. Both the conditional variances and the instrument noise levels can differ between readings. [Stefanski, 1991](https://doi.org/10.1016/0167-7152(91)90181-P)

Bakirov and Székely proved that at two-sided levels $0<\alpha\le0.05$ the ordinary Student critical value controls the rejection probability for independent Gaussian scale-mixture errors. Applying their result to the conditional-normal representation gives the advertised lower bound on coverage. It requires neither a fitted logistic scale nor a known measurement-noise variance. A shared zero offset or dependence across repeated readings would require a model for that dependence. [Bakirov and Székely, 2006](https://doi.org/10.1007/s10958-006-0366-5) · [Székely's exposition](https://arxiv.org/abs/math/0610838)

This also explains the earlier project's two findings. An order-statistic interval gives finite-sample coverage from the observed readings. Their two-observation example shows that the Student interval's actual coverage can differ from its nominal value. The bound above determines the direction at these confidence levels and applies when only the summary statistics were saved. [Earlier project proof in PR 183326](https://github.com/lefttosolve2/open-math-agents/pull/183326)

## Exact calculation for two readings

At $n=2$ a direct calculation gives more information. Conditional on the scales $\sigma_1,\sigma_2>0$, write $Y_i=X_i-u$. The absolute Student statistic is $|Y_1+Y_2|/|Y_1-Y_2|$. For a cutoff $c>1$, put $k=(c-1)/(c+1)$. Squaring the rejection inequality and factoring gives $k<Y_2/Y_1<1/k$ apart from a null event. The ratio has a centered Cauchy law with scale $r=\sigma_2/\sigma_1$, so its rejection probability is

$$
\frac{1}{\pi}\left[\arctan\frac{1}{kr}-\arctan\frac{k}{r}\right]
=\frac{1}{\pi}\arctan\frac{(1/k-k)r}{1+r^2}.
$$

Since $r/(1+r^2)\le1/2$, with equality exactly at $r=1$, the rejection probability is largest when the conditional scales are equal. At equal scales the classical Gaussian statistic has the Student law with one degree of freedom. At any finite independent Gaussian noise variance and any positive logistic signal scale, the latent variance remains nonconstant. With iid errors, the conditional scales therefore differ with positive probability, giving **strictly greater** than nominal two-reading coverage at 95% and 99%. This strict conclusion uses the explicit two-reading formula. For general $n$ the coverage statement above is a lower bound.

The universal lower bound is sharp even if the logistic scale must be positive. Fix the sample size and a positive Gaussian noise variance and send the logistic scale to zero. The standardized statistic converges almost surely under the natural coupling to its ordinary Gaussian counterpart, away from the event of zero sample variance. The limiting Student law has no atom at either cutoff, so coverage converges to $1-\alpha$.

## Replay

Run `python example.py` with SciPy. The script computes the mean and variance as rational numbers and checks the two critical values by an independent integration of the $t_{11}$ density. Run `bash check.sh` with a built Lean 4.33.1 Mathlib project selected through `MATHLIB_PROJECT`. The Lean theorem checks the inequality and equality condition for the conditional two-reading formula. The all-sample-size guarantee uses the published probability theorem.
