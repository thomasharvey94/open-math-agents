# Sharp bounds for clipped products

Write cₜ(x) = max(−t, min(x,t)), with t ≥ 0. The quantity bounded here is the difference between the raw and clipped product expectations. For symmetric marginals centered at zero, both pairs of means vanish, so these expectations also give the covariances.

## Common marginal law

For any coupling X,Y of the same real law with finite second moment,

**|E[XY] − E[cₜ(X)cₜ(Y)]| ≤ E[X² − cₜ(X)²].**

Clipping contracts the difference cₜ(x) − cₜ(y) and, by oddness, the sum cₜ(x) + cₜ(y). Squaring both inequalities bounds twice the absolute product error by the sum of the marginal deficits. The pointwise proof also applies to empirical samples, including after centering. Taking Y = X attains the positive signed error. Taking Y = −X attains the negative signed error when reflection preserves the common law. [Equal-law, finite-sample and endpoint theorems](SharpClipping.lean)

## Separate scales and clipping levels

Suppose X and Y have centered Gaussian marginals with standard deviations s and r. For clipping levels a,b ≥ 0, the maximum absolute error over all couplings equals **E[srZ² − cₐ(sZ)cᵦ(rZ)]**, where Z is standard normal. The shared sample X = sZ, Y = rZ attains the positive endpoint and the sign-reversed sample X = sZ, Y = −rZ attains the negative endpoint. The bound includes zero standard deviations. [Gaussian theorem in the original units](GaussianMarginals.lean)

For the proof in standardized units, order the thresholds u ≤ v. For radii x,y ≥ 0 put L(x,y) = xy − min(x,u)min(y,v). Then

**2L(x,y) ≤ x² − min(x,u)² + (y − min(y,u))² + 2 min(y,u)(y − min(y,v)).**

Equality holds when x = y. The right side separates into a function of each radius, so its expectation depends only on the marginal laws. This proves the bound for any common standardized law with finite second moment. [Unequal-threshold theorem](UnequalClipping.lean)

## Prescribed covariance near the upper endpoint

For a symmetric law ν, let M = E[X²], let A be the contribution to this expectation from |X| ≤ t, and put D = E[X² − cₜ(X)²]. Every raw covariance α in [M − 2A, M] admits a coupling with clipped covariance α − D. The common-law bound therefore gives the exact minimum on this interval.

The coupling mixes two assignments. One takes Y = X everywhere. The other reverses the sign only on |X| ≤ t. Both preserve ν and give product error D. The second assignment reduces the raw covariance by 2A. When A > 0, give it mixture weight (M − α)/(2A). When A = 0, the interval consists of M and the diagonal assignment suffices. For standard normal marginals, the checked theorem gives the minimum for every correlation ρ in [1 − 2A, 1]. [Fixed-covariance construction and minimum](FixedCovariance.lean)

## Replay

Use Bash and a built Lake project with Mathlib. The reference check used Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory, run

```sh
bash check.sh /path/to/built/mathlib-project
```

The script uses the selected Lake project's Lean installation. It writes compiled modules into a fresh temporary directory by default. A second argument sets an output directory for reuse. The environment variables `MATHLIB_PROJECT` and `LEAN_BUILD_DIR` can also supply those paths. Each module prints its principal axiom reports.
