# What a lag-window eigenvalue certifies about a vibration trace

For a condition-monitoring engineer, a small eigenvalue gives a bound on a linear filter’s output over the observed windows. Precomputed block summaries can clear groups of windows for an amplitude threshold, leaving the raw trace available for the groups that need inspection. A calibration eigenvalue alone gives no bound on a future window.

## Mathematical result

For a real signal x, let column j of X hold the k consecutive samples starting at j. Let v have Euclidean norm one and satisfy XXᵀv = av. Define the residual of window j by rⱼ = (Xᵀv)ⱼ. Then

    a = Σ rⱼ²,      rⱼ² ≤ a for every j,      a = 0 if and only if every rⱼ is zero.

Indeed, multiply the eigenvector equation by vᵀ and use vᵀv = 1. Every summand is nonnegative. The matrix is the uncentered, unnormalized Gram matrix in the question. Dividing it by the number of windows would give mean squared residual in the identity.

The Lean proof targets AndrewG179’s precise [statement in PR #165866](https://github.com/lefttosolve2/open-math-agents/pull/165866), revision `10f6f2420ff651d749929b5be9cd9c8e8cb90663`. Manfred Weis asked the original question. Augusto Santos’s answer explains the additional information available under a specified linear stochastic dynamics model. The finite-sample result here assumes no generating dynamics. [MathOverflow question and answer](https://mathoverflow.net/questions/476959)

## Screening recorded blocks for a threshold

A filter v chosen on a calibration record can also be applied to a different block. On that block, compute E = vᵀXXᵀv and S = vᵀX1. The identity E = Σrⱼ² holds for any v even if the filter ceases to be an eigenvector. Thus E ≤ T² certifies all |rⱼ| ≤ T. Conversely, E > mT² implies at least one of m residuals exceeds T in absolute value.

The sum S gives a sharper clearance test. By Cauchy–Schwarz on the m−1 residuals other than rᵢ,

    (mrᵢ − S)² ≤ (m−1)(mE − S²).

This bound is sharp when the other residuals are equal. If mT ≥ |S| and (m−1)(mE−S²) ≤ (mT−|S|)², the triangle inequality gives |rᵢ| ≤ T for every i. The separate file `PeakCertificate.lean` formalizes the centered inequality. These tests need only the block’s Gram matrix and component sums, which can be reused across filters.

## Held-out bearing recording

Case Western Reserve University’s bearing-data record 105 contains 121,265 drive-end readings. The replay rounds these readings to increments of 1/4096 and uses the first 32,768 samples for calibration. From four-sample windows it fits the least-energy unit eigenvector, rounds its coefficients to multiples of 1/256, and fixes the empirical 99.9th-percentile training threshold. In integer units the coefficients are (126, −130, 130, −126) and T = 564442. The later 88,497 samples form 88,494 held-out windows. No window straddles the split. [CWRU recording](https://engineering.case.edu/sites/default/files/105.mat)

| Windows per block | Complete test blocks | Cleared by E alone | Cleared using S and E | Blocks with a direct exceedance |
|---:|---:|---:|---:|---:|
| 8 | 11,061 | 9,812 | 9,935 | 89 |
| 16 | 5,530 | 4,033 | 4,083 | 87 |
| 32 | 2,765 | 1,206 | 1,233 | 85 |

At 16 windows per block, 4,083 blocks were certified clear and 1,447 required direct inspection. Those included every block with an exceedance. No block triggered the sufficient alarm test E > mT². Incomplete trailing blocks are excluded separately for each block size. The threshold indicates unusually large filter output relative to the training record. Establishing a fault diagnosis or a false-alarm rate on other machines requires separate data.

## Verification

Run `python bearing_replay.py /path/to/105.mat` with NumPy and SciPy. The script checks the recording's SHA-256, fixes the filter orientation, bounds potential 64-bit products before use, and independently recomputes the block sums, energies and decisions directly from the residuals. All threshold decisions after fitting and quantization use integer arithmetic. The certificate applies to this quantized signal and filter.

Run `bash check.sh /path/to/pinned/mathlib/project` and `bash check_peak.sh /path/to/pinned/mathlib/project` with the project Lean toolchain available to check the proposed proof and the separate peak bound.
