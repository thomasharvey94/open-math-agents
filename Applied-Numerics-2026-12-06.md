# Applied numerics: checked proofs and exact examples — 6 December 2026

[Download the supplemental archive](Applied-Numerics-2026-12-06.zip) (SHA-256 `8136ffadae135f715b10372d8c3c838473bd225002b33566bca4c982a0b5b5f4`). The archive contains source, human-readable notes, small input fixtures, and a `SHA256SUMS.txt` manifest. It excludes build caches, compiled Lean objects, and private receipts.

## Included applications

- **Romberg extrapolation:** checked positive estimate and counterexample for when a fourth-order bound can be inferred; exact rational quadrature example. The official proof is accepted by the local Lean 4.33.1 project checker with only standard foundational axioms. Its recomputed SHA-256 is `1a01eac46b79e8f296d9cc7484ad3653c94b608bfcab0b790851428e00c343c0` (also recorded in the README and manifest).
- **Gaussian threshold classification:** checked counterexample to the proposed two-root rule, an arbitrary-precision log-domain solver, and 96 constructed-root plus boundary-case tests. The Lean disproof checks the unchanged statement from jaredwilder’s prerequisite PR #111396; reported numerical brackets are not directed-rounding certificates.
- **Maximum-entropy martingale rows:** global optimizer theorem, Python row solver, benchmark, and numerical cross-check. Timing and floating-point checks are empirical; the Lean theorem is exact.
- **Langevin Euler bias:** checked Gaussian adjoint-residual result plus two standalone Lean extensions (`Minimax.lean`, `HoldingClock.lean`); SciPy quadrature is a separate numerical check.
- **Network walk growth:** exact Lean Rayleigh bounds and Karate-club graph certificates, with a Python ranking script. Edge additions are hypothetical; the baseline network data are the NetworkX Karate Club fixture. `EigenBridge.lean` is included after a pinned Lean check: it shows the maximal algebraic Rayleigh quotient is an eigenvalue. It does not prove the absolute-value spectral-radius bound, so that identification remains an interpretation rather than a formal result.
- **Additive assignment sensitivity:** exact rational Karp minimum-cycle-mean computation with potential and attaining-cycle certificate, brute-force tests, and an 80-row dispatch fixture. The objective is the additive assignment sum under independent per-entry perturbations.
- **Spatial covariance modes:** finite-coordinate leakage bound `outside energy ≤ residual²/gap²`, exact rational example, and Lean proof. The spectral-gap input is assumed certified; the note does not assert a continuous-kernel or discretization theorem.
- **Integer quantization:** checked exact-recovery classification and independent enumerations/matrix example. The official checker accepted the proof with only standard foundational axioms.

## Reproduction

The source READMEs give per-artifact commands and record assumptions. Python numerical scripts require the packages noted in those READMEs. Lean proofs were checked against the pinned Lean 4.33.1 / Mathlib project; standalone application files can also be checked with the corresponding scripts where included. The official wrappers under `*/proofs/` import their exact statement modules under `*/OMAStatements/` and retain `*/statements/` copies for inspection.

This is a source archive, not a claim that every empirical input or every model assumption is independently certified. In particular, finite-dimensional covariance gaps and continuous/discretization claims are clearly separated in the spatial-covariance note.
