# A recording budget for correlated Gaussian sensor frames

Suppose consecutive records come from a stationary jointly Gaussian array with constant channel means and separable covariance

$$\operatorname{Cov}(X_t,X_u)=\rho^{|t-u|}\Sigma,\qquad -1<\rho<1.$$

The aim is to estimate the cross-channel correlation matrix of $\Sigma$. With 32 channels, the following fixed designs give simultaneous absolute error at most 0.20 with at least 95% probability. They continue to work when the common temporal coefficient is close to one. A lab can choose a design based on what it knows about persistence and whether the output will be used as a covariance matrix downstream.

| What the lab knows or needs | Consecutive raw frames | Estimate |
| --- | ---: | --- |
| The common temporal coefficient is known | 373 | One positive semidefinite correlation matrix |
| The common coefficient is unknown and only pair estimates are needed | 751 | Each pair has its own projection |
| The common coefficient is unknown and the output must be positive semidefinite | 811 | One positive semidefinite correlation matrix |

These are sufficient designs. The unknown-coefficient counts do not require a pilot estimate. All channels must have positive marginal variance. The same model permits singular cross-channel covariance, including duplicate channels. The method assumes a shared temporal coefficient, joint Gaussianity, complete equally spaced frames, stationarity, and a recording window selected independently of its values. It does not cover arbitrary serial dependence. The [independent-record design and integer certificate](../orientation.md) provide the probability bound used below.

## Known temporal coefficient

Apply the temporal whitening transform to the 373 rows. Its first output is $\sqrt{1-\rho^2}X_0$, followed by $X_t-\rho X_{t-1}$. The resulting row noise vectors are independent with covariance $(1-\rho^2)\Sigma$. Their means lie in the span of the known column $d=(\sqrt{1-\rho^2},1-\rho,\ldots,1-\rho)^\top$. Orthogonally project away $d$. In an orthonormal basis for the remaining space the 372 rows are iid centered Gaussians with covariance proportional to $\Sigma$. Their Gram matrix has exactly the law, up to a scalar, of the centered Gram matrix from 373 independent records. Normalizing its diagonal gives the desired estimate.

## Unknown temporal coefficient

Observe frames $0,1,\ldots,2m$. Condition on the even frames and write $Y_j=X_{2j+1}$ and $D_j=X_{2j}+X_{2j+2}$ for $0\le j<m$. Let $b=\rho/(1+\rho^2)$. For a channel-mean vector $\mu$,

$$Y_j=(1-2b)\mu+bD_j+E_j,\qquad
 E_j\sim N\left(0,\frac{1-\rho^2}{1+\rho^2}\Sigma\right).$$

The residual vectors are mutually independent and independent of all even frames. To see this, center the variables and subtract $b$ times the two neighbors. Its covariance with any frame $u$ is a scalar times $\Sigma$. When $u\ne2j+1$ the scalar is $\rho^d-b(\rho^{d-1}+\rho^{d+1})=0$ for $d=|u-2j-1|$. When $u=2j+1$ the scalar is $(1-\rho^2)/(1+\rho^2)$. Joint Gaussianity converts these zero cross-covariances into independence.

For the common design, construct the $m$-row matrix whose first column is one and whose remaining columns are the 32 observed neighbor-sum series. Choose an orthonormal basis for a 33-dimensional space containing those columns. If the design is rank deficient, fill the remaining dimensions by any deterministic rule using only the even frames. Projecting the odd rows off this space eliminates their conditional means *without knowing* $b$. With $m=405$, any orthonormal basis of the residual space gives 372 independent Gaussian residual rows conditionally on the even frames. Their covariance is a positive scalar times $\Sigma$. The Gram law therefore gives the same joint guarantee as in the known-coefficient design. The number of raw frames is $2(405)+1=811$.

For a fixed channel pair, its intercept and two neighbor columns fit in three dimensions. Choosing $m=375$ leaves the same 372 residual dimensions, and requires $2(375)+1=751$ raw frames. Different pairs can use different projections. Conditional on the even frames each pair has exactly its corresponding independent-record marginal error law. The [373-record certificate](../orientation.md) bounds every pair's failure probability by $0.05/496$, so the union bound works for all 496 pairs even though their projections differ. The resulting array of pair estimates need not be positive semidefinite. The common design avoids that issue. For $n\le32$ channels it needs $2(373+n)+1$ frames.

## Replay

The [spatial extension](grid.md) treats an entire multispectral image with unknown horizontal and vertical correlations. Run `python verify.py` with NumPy and SymPy. It verifies the Gaussian bridge covariance identities using rational arithmetic for six positive, negative and zero temporal coefficients, then checks the implementations on a reproducible correlated array. `frames.py` computes the estimates with QR projection and diagonal normalization. The residual Gram uses the projected data directly. Centering those residual contrasts a second time would change their sampling law. Counts and probabilities above come from the derivation and the independent-record certificate, rather than from the numerical checks.
