# Calibration from one spatially correlated multispectral image

With 32 channels, one **32 by 32** image suffices to construct a positive semidefinite channel correlation matrix with simultaneous error at most 0.20 at 95% confidence under the spatial Gaussian model below. If only the individual correlations are wanted, **30 by 30** suffices. No spatial correlation parameters need to be supplied. The stated sizes are sufficient for these constructions.

Assume a constant channel mean and a jointly Gaussian field with separable covariance $K\otimes\Sigma$ across pixels and channels. The pixel precision $Q=K^{-1}$ is positive definite. Every selected interior pixel has the same positive precision diagonal $d$, links only to its four nearest neighbors, and has common horizontal and vertical precision entries $h,v$, respectively. The values $d,h,v$ are unknown. The boundary may have different precision rows consistent with these interior rows and positive definiteness. The channel covariance $\Sigma$ may be singular but has positive diagonal. The population channel correlation at each pixel equals the correlation matrix of $\Sigma$. An image of one approximately homogeneous calibration target is a possible setting for this model. Spatial changes in the target mean or different spatial correlation laws across bands require a different analysis.

Select alternating interior pixels in checkerboard order. Write $U$ for the selected set and $B$ for all other pixels. Then $Q_{UU}=dI$. At each selected pixel $i$, let $H_i$ and $V_i$ be the sums of its two horizontal and two vertical neighbor vectors. Conditional on the complementary pixels, the selected readings are independent Gaussians with common covariance $\Sigma/d$ and means

$$
\mu - (h/d)(H_i-2\mu) - (v/d)(V_i-2\mu).
$$

For a direct derivation without inverting $\Sigma$, write the residual after subtracting the displayed mean as the $i$th component of $Q(X-\mu)/d$. Its covariance with the original field is $(QK)_{ij}\Sigma/d=\delta_{ij}\Sigma/d$. Residuals on selected sites have covariance $Q_{ij}\Sigma/d^2$, which equals $\delta_{ij}\Sigma/d$ there. All these vectors are jointly Gaussian, so the residuals are independent of the complement and of one another.

For a single common Gram matrix, use $m=372+1+2(32)=437$ of these sites selected in a fixed spatial order. Project off an intercept and all 64 horizontal and vertical neighbor-sum columns. In their orthogonal complement, allow exactly 372 rows by completing the nuisance space to dimension 65 using only complementary pixels when needed. Their conditional law gives the same Gram matrix distribution as 373 independent, sample-centered Gaussian records, up to an irrelevant scalar. A 32 by 32 patch contains 450 interior pixels of one checkerboard color, enough to choose the 437 sites. Selection based on values would change this argument.

For each pair separately, project off one intercept and its four neighbor features. The calculation requires 377 selected sites per pair. A 30 by 30 patch contains 392 eligible sites. The per-pair failure bounds and union bound are those of the [independent-record certificate](../orientation.md). Pair-specific estimates need not form a positive semidefinite matrix. The [temporal derivation](README.md) gives the corresponding counts for recordings in time.

The [Lean proof for arbitrary finite Gaussian fields](GaussianField.lean) verifies the covariance of any pair of spatial filters, independence of entire multichannel rows, and independence of the full residual array from all selected complementary readings. Its `precision_rows` theorem uses the inverse matrix identity and zero off-diagonals between selected sites. The QR nuisance projection and the frame-count derivations above use these facts in a written probability argument.

Run `python verify.py` for the finite precision-matrix checks and an implementation replay. Use `grid_correlation(image, "common")` or `grid_correlation(image, "pair")` from `frames.py`, with the input in row, column, spectral-channel order. Run `bash check.sh` in the pinned Lean 4.33.1 project to replay the formal independence proof.
