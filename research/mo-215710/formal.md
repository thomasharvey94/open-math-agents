# Machine-checked concentration for Pearson correlations

The [standalone proof](proofs/mo-215710.lean) combines the dimension reduction, the two-factor eccentricity law and geometry, and the arbitrary-dependence marginal bound. The [local project checker verdict](proof-verdict.json) covers the entire statement. The sharper numerical recording budgets have separate [integer certificates](orientation.md).

The statement specifies independent rows from a probability measure with standard normal coordinate marginals. It defines sample centering and the Pearson denominator from the observations. The marginal-normal proof permits arbitrary dependence among coordinates of a row.

For $a=t/[2(2+t)]$, the Lean proof obtains the following simultaneous bound, which also implies the marginal-normal clause as stated in the project file:

$$
\Pr\{\max_{i<j}|r_{ij}-R_{ij}|\ge t\}
\le N(N+1) e^{-Ta^2/64} + 2N e^{-Ta/2}.
$$

The fixed fourth moment $E[Z^4]=3$ and the Gaussian integral $E[e^{3Z^2/8}]=2$ are both proved from Mathlib. For a centered product $Y=X_iX_j-R_{ij}$, the proof shows $E[e^{sY}]\le e^{16s^2}$ for $|s|\le 1/64$. It dominates the second-order exponential remainder by

$$4s^2(e^{3X_i^2/8}+e^{3X_j^2/8}).$$

This estimate explains why separate standard normal marginals suffice. Factoring the exponential moment over independent rows and taking $s=a/32$ gives the cross-moment tail. The sample-mean tail follows from the single Gaussian coordinate moment-generating function. A deterministic finite-sample lemma shows that accuracy of the raw moments and sample means implies accuracy of every Pearson coefficient. Counting the triangular array of raw second moments gives the displayed dimension factor.

## Proof modules

| File | Verified result |
|---|---|
| `PearsonSample.lean` | The raw-moment and sample-mean criterion, including centering, controls the actual Pearson estimator. It yields a simultaneous bound for all pairs. |
| `MeanTail.lean`, `SamplingTheorem.lean` | A second proof route derives a finite-sample simultaneous variance bound for iid standardized rows whose coordinate products have finite variance. |
| `NormalMoments.lean`, `GaussianBound.lean` | Standard normal fourth moment, product variance at most three, and a complete explicit Chebyshev inequality for the correlation matrix under arbitrary Gaussian marginals. |
| `ExpEnvelope.lean` | The Gaussian exponential integral and the pointwise exponential remainder estimate. |
| `RowChernoff.lean` | A two-sided finite-sample Chernoff inequality for iid observations of any measurable scalar row statistic with the required exponential moments. |
| `GaussianChernoff.lean` | A sub-Gaussian-rate two-sided bound for each sample cross moment and the Gaussian tail bound for each sample mean. |
| `MarginalTheorem.lean` | The full proposition `OMA.S_mo_215710.marginalNormalBound`. |
| `PearsonBounds.lean` | For the jointly Gaussian argument, the principal-axis cosine formula implies the two distortion endpoints, the tolerance-to-eccentricity threshold, and the finite-plane probability reduction. |

Run `bash check.sh` in the project's Lean 4.33.1 environment, setting `MATHLIB_PROJECT` to the existing built project if necessary. The script builds the statement and the supporting marginal-normal and angle modules, then prints the axioms of their four principal results. The project-format files below carry the distributional proofs.

## Project submissions

The [two-step reduction](reductions/mo-215710.R1.lean) proves that selecting any pair of coordinates maps the original joint Gaussian to the Gaussian with the corresponding two-by-two covariance submatrix. This remains true for singular matrices. The sample Pearson coefficient for that pair is preserved under the same projection, row by row. Applying the rank-two result to the projected data and taking a union over the $\binom N2$ pairs proves the arbitrary-rank joint-normal clause.

The two reduction steps are the rank-two bound (H1) and the arbitrary-copula marginal bound (H2). The [standalone proof of H2](proofs/mo-215710.R1.H2.lean) establishes the latter. The rank-two reduction splits H1 into a sampling law and a geometric comparison.

Using the proposed prerequisites locally, the project's checker accepted the reduction and H2 with only `propext`, `Classical.choice` and `Quot.sound`. The [reduction verdict](reduction-verdict.json) and [H2 verdict](marginal-verdict.json) record these local runs. The public checker requires the statement on main before the reduction, and the reduction on main before H2.

The [rank-two reduction](reductions/mo-215710.R1.H1.R1.lean) divides the remaining argument into the exact beta distribution of the centered two-channel determinant and a comparison between the latent plane and all observed channel pairs. The [complete proof of the comparison](proofs/mo-215710.R1.H1.R1.H2.lean) constructs a two-column factor for every positive semidefinite matrix of rank at most two, proves that its linear image has the prescribed Gaussian law, and verifies that every offending sample correlation forces a large distortion of the same plane. It includes singular covariance matrices, repeated channels and opposite channels. The [comparison verdict](geometry-verdict.json) records kernel acceptance with the three standard axioms.

The [sampling proof](proofs/mo-215710.R1.H1.R1.H1.lean) identifies the standardized determinant of the actual centered two-channel sample with a beta distribution of parameters $((T-2)/2,1)$. It includes the almost-sure nonzero-trace argument and the loss of one Gaussian degree of freedom per column. The [derivation](eccentricity.md) explains how circular symmetry and a one-dimensional beta moment recurrence identify the law. The [sampling verdict](eccentricity-verdict.json) records acceptance by the project's local kernel checker with the three standard axioms. Together with the geometric comparison, this proves both steps of the rank-two reduction.
