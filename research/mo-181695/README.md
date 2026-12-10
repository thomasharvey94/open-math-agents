# Qualifying an estimated sensor mode

An array-calibration engineer can use a perturbation bound to qualify how much an estimated mode points into an unwanted reference subspace. A sampling model answers another question: how often will this calibration procedure meet a chosen tolerance? Counting repeated frames as independent measurements can materially change the latter answer.

## What the project theorem establishes

Suppose the reference operator R is symmetric and has an orthonormal eigenbasis bᵢ with eigenvalues λᵢ. The observed operator S has a unit eigenvector v with eigenvalue μ. Select any unwanted reference modes t such that |λᵢ−μ| ≥ δ > 0 on t. Then

    (Σᵢ∈ₜ ⟨bᵢ,v⟩²)¹ᐟ² ≤ ‖(R−S)v‖/δ ≤ ‖R−S‖/δ.

Taking components in the reference basis gives ⟨bᵢ,(R−S)v⟩ = (λᵢ−μ)⟨bᵢ,v⟩. Squaring, summing over t, and applying Parseval proves the result. When t is the orthogonal complement of the desired signal space, the left side is the sine of the misalignment angle. A deterministic tolerance requires a justified operator-error bound and spectral separation. Neither is automatically known just because a sample covariance was computed.

The Lean proof discharges AndrewG179’s full [statement in PR #169867](https://github.com/lefttosolve2/open-math-agents/pull/169867), revision `5e530db680353e5ac1f4c76a44cc949d37b5b87e`. Federico Poloni’s [answer to the original question](https://mathoverflow.net/a/181791) distinguishes an asymptotic distribution from a non-asymptotic perturbation bound. This proof formalizes the latter. The numerical example below compares both with a finite-sample reference law.

## Two-channel qualification model

At each independent calibration shot observe (2U,V), where U and V are independent fair signs. The population mean is known to be zero. The covariance is diag(4,1), so the true signal mode is the first axis. With n shots, the uncentered sample covariance has the same diagonal and off-diagonal 2r, where r is the average of the n sign products UV. These assumptions describe a controlled model; ordinary mean-subtracted sample covariance has a different law.

Set g = √(9+16r²). The leading sample eigenvalue is μ = (5+g)/2. A corresponding eigenvector is (1,t), with t = 4r/(3+g). Its squared leakage into the second channel is t²/(1+t²) = (g−3)/(2g). The population-to-sample operator error is 2|r|, and the noise-mode gap is μ−1. Their ratio, |t|, is the deterministic upper bound. The separate Lean theorem in `TwoChannel.lean` checks the eigenvector equations and exact leakage formula.

Use a leakage tolerance of 0.10 (about 5.74°). The perturbation bound certifies the tolerance when |r| ≤ 5/33. Exact leakage meets the tolerance when 9 ≥ (1−2·0.10²)²(9+16r²). These two inequalities can be checked with rational arithmetic. At n = 92, outcomes with |nr| = 14 satisfy the exact tolerance but fall outside the perturbation certificate. Their combined probability is about 5.76%.

| Independent shots | Exact probability of meeting tolerance | Probability the perturbation bound certifies it | First-order normal approximation |
|---:|---:|---:|---:|
| 16 | 54.55% | 54.55% | 45.22% |
| 64 | 73.96% | 73.96% | 77.06% |
| 92 | 88.26% | 82.50% | 85.05% |
| 128 | 90.73% | 90.73% | 91.08% |
| 256 | 98.54% | 98.54% | 98.38% |

The exact probabilities sum the binomial weights of the accepted sign counts. For the approximation, the signed angle is ½ arctan(4r/3); the central limit theorem and its derivative at zero give asymptotic angle variance 4/(9n). The discrete finite-sample probabilities oscillate as the admissible sign-count range changes.

If every independent shot is instead stored as 16 identical frames, 256 recorded frames contain only 16 independent shots. Their covariance matrix equals that from the 16 underlying shots. In this model the true probability of meeting the angle tolerance falls from 98.54% to 54.55%. The deterministic bound for any particular realized matrix is still valid.

## Replay

Run `python calibration.py` to enumerate exact binomial probabilities and evaluate the asymptotic approximation. Only the final display and the normal approximation use floating point. Use `bash check.sh /path/to/pinned/mathlib/project` for the project theorem and `bash check_calibration.sh /path/to/pinned/mathlib/project` for the example with the project's Lean toolchain.
