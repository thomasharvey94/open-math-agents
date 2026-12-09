# Covariance after two sensor channels saturate

For centered Gaussian marginals, a limit of **2.77870 standard deviations on each channel** guarantees that clipping changes covariance by at most **1% of σ₁σ₂**, even if the joint dependence is unknown. The factor is sharp over all couplings. Specifying a raw correlation can narrow the range substantially. For example, with standard normal marginals, a raw correlation of 0.9 and a one-standard-deviation limit, the clipped covariance can take every value from **0.41605855096… to 0.51605855096…**. [Sharp bound, exact endpoints and threshold calculator](envelope/README.md)

The original MathOverflow question specifies marginal variances and covariance. This package covers both the arbitrary-dependence interpretation and, separately, a jointly Gaussian calculation. The latter has a substantial prior literature, including a paper written in response to this question. [Original question](https://mathoverflow.net/questions/255436/covariance-of-censored-clipped-gaussians) · [Voigtlaender on Price's theorem](https://doi.org/10.1007/s10959-020-01017-w)

### Formal verification

- The proposed project statement by **DanielSiwecki** bounds the error using the root-mean-square clipping errors, allowing zero variance and arbitrary dependence. The local Left to Solve checker accepted our proof against that statement with the standard Lean axioms. The earlier statement PR is the prerequisite for an upstream proof submission. [Proposed statement](https://github.com/lefttosolve2/open-math-agents/pull/150533) · [Checked proof](proofs/mo-255436.lean)
- A separate Lean development proves the sharper error envelope and attainment for unequal scales and thresholds, applies it directly to Gaussian marginals, and proves an exact fixed-covariance minimum in the high-correlation regime. [Formal results and reproduction](sharpformal/README.md)
- Exact rational arithmetic checks a hypothetical saturation replay of NIST's 36 observed ozone-monitor calibration pairs. Fixed-point interval arithmetic checks the supplied Gaussian transport bounds, with an independent quadrature comparison for the joint-normal calculation. [Experiments, data and reproduction](envelope/README.md)

The RMS formula can be independently checked at seven parameter values with `python rms_replay.py`. The official-format proof imports the statement under the project module name `OMAStatements.S_mo_255436`. [Statement file](statements/mo-255436.lean)
