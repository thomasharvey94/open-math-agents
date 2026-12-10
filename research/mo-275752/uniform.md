# What changes if every respondent has the same chance of replying?

The original 100-person profile has independent missing-response probabilities from 0.5 to 0.9, giving 30 expected responses. With the same expected count and uniform independent response probability 0.3, the worst mean squared error of the estimated **sum** is between 181.454470347 and 181.454470348. Selecting exactly 30 respondents uniformly reduces the worst sum risk to between 177.129044655 and 177.129044656. The heterogeneous independent profile has a witnessed risk above 210.028, at least 15.7% more than the homogeneous independent design. Divide each number by 10,000 for the squared error of the population **mean**. These calculations assume a Gaussian population with unit marginal variances, sampling independent of its values, and optimal prediction for the specified covariance.

## Symmetrizing the covariance

For a fixed mask with observed set $O$ and missing set $M$, the missing-sum risk is the minimum, over predictors based linearly on the observed values, of $v^T\Sigma v$. Here $v_i=1$ on $M$ and the entries on $O$ are unrestricted. This minimum is concave in the covariance since each fixed predictor gives a linear objective. Under any permutation-invariant mask law the expected risk is also permutation-invariant. Averaging the covariance over all coordinate permutations preserves positive definiteness, preserves the unit diagonal, and weakly increases risk by concavity. It therefore suffices to consider a common off-diagonal correlation $\rho$ with $-1/(n-1)<\rho<1$.

If $k$ responses are missing and $h=n-k$ are observed, the covariance of their two sums is $kh\rho$. Each observed value has covariance $k\rho$ with the missing sum. For $h>0$ the optimal predictor uses the same coefficient $k\rho/[1+(h-1)\rho]$ on every observed value. The resulting risk is

$$R_k(\rho)=k+k(k-1)\rho-\frac{k^2h\rho^2}{1+(h-1)\rho}.$$

When $h=0$, drop the last term. When $k=0$ the risk is zero. For $h,k>0$, the second derivative is $-2k^2h/[1+(h-1)\rho]^3$. Hence the average over $k$ is concave. Its derivative at zero is $E[k(k-1)]\ge0$, so one may maximize over $0\le\rho\le1$ using limits at a singular endpoint. For independent missing probability $w$, average over $k\sim{\rm Binomial}(n,w)$. The [rational replay](uniform.py) brackets the derivative zero by bisection and bounds the maximum by the two endpoint tangents. With $n=100$ and $w=0.7$ the maximizing correlation is about 0.12854618.

## A uniform sample of fixed size

If exactly $h$ respondents are observed uniformly, use $c$ times the sum of observed values to predict the missing sum. Every pairwise covariance in the resulting expected squared error has coefficient proportional to

$$ k(k-1)-2ckh+c^2h(h-1).$$

For $h,k>1$, set $c=[kh-\sqrt{kh(n-1)}]/[h(h-1)]$. The coefficient vanishes. The risk of this particular predictor is then $k+hc^2$ for **every** unit-diagonal covariance. Equality with the optimal predictor occurs at the equicorrelation value $\rho_*=[\sqrt{hk/(n-1)}-1]/(h-1)$, since $c=k\rho_*/[1+(h-1)\rho_*]$. This proves the stated fixed-size optimum without numerical optimization. The replay uses an integer square root to enclose its value.

The comparison concerns three specified sampling designs. It does not assume that realized respondents can be selected after seeing their answers. The [original question](https://mathoverflow.net/questions/275752) specifies the individual missingness probabilities. [Kay0k1's formal result](https://github.com/lefttosolve2/open-math-agents/pull/167333) explains why those probabilities alone cannot determine a unique optimum.
