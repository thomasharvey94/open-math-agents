# Reusing a Lanczos basis after a sparse symmetric matrix edit

The two leading eigenvalues determine the highest vibration frequencies of a unit-mass spring model. After changing a few spring stiffnesses, an engineer can use the old search space to enclose both updated eigenvalues, accept the answer if the intervals are narrow enough, or rerun an eigensolver. The same calculation applies to any signed low-rank change to a real symmetric matrix. [Original MathOverflow question](https://mathoverflow.net/questions/163537/lanczos-algorithm-with-thick-restart-on-a-dynamic-matrix) · [Computational Science cross-post and answer](https://scicomp.stackexchange.com/questions/11399/lanczos-algorithm-with-thick-restart-on-a-dynamic-matrix)

## What to keep from the previous solve

Keep an orthonormal basis Q of r retained vectors **and the full old products AQ**. Put P = I − QQᵀ. Obtain bounds a, b for the old Rayleigh quotient on the orthogonal complement of Q. A verified spectral or model bound suffices. A discarded Ritz value alone gives no guaranteed upper bound there.

The retained information fixes C = A − PAP, including both mixed blocks. For any symmetric edit D, define

```text
L = C + aP + D
H = C + bP + D
```

For every index j in descending order, λⱼ(L) ≤ λⱼ(A+D) ≤ λⱼ(H). Each bound is sharp over symmetric matrices consistent with the stored blocks and complementary bounds. The old matrices C + aP and C + bP realize the endpoints simultaneously for every j. The meaning of sharpness refers to this information model. Additional structure known about the original matrix, such as its exact sparsity pattern, can tighten the intervals.

The Lean proof verifies monotonicity directly using Mathlib’s ordered real eigenvalues. The first j+1 eigenvectors of the lower operator and the orthogonal complement of the first j eigenvectors of the upper operator share a nonzero vector by dimension counting. Expanding its Rayleigh quotient in both eigenbases gives the comparison.

## How the small solve works

Compute T = QᵀAQ and F = AQ − QT. Write the edit as D = UJUᵀ with J symmetric, allowing positive and negative changes. Both endpoint matrices act as a scalar outside span(Q, F, U). On this subspace the endpoint with tail value t is the restriction of

```text
tI + Q(T−tI)Qᵀ + FQᵀ + QFᵀ + UJUᵀ.
```

Build an orthonormal basis of these columns, diagonalize the resulting small matrix, and include the eigenvalue t with its complementary multiplicity. Omitting these scalar eigenvalues can give a wrong second eigenvalue. The active dimension is at most 2r + rank(D); the implementation uses at most 2r + columns(U) dimensions and also works with redundant update columns. With an exact invariant retained space, F vanishes. The bounds permit approximate retained vectors through their measured residual columns.

Update or discard the old projected recurrence when changing A. In exact arithmetic, if a retained subspace is invariant for A and D annihilates it, every new Krylov power started inside it is identical to the old one. For example, the old diagonal (7, 6, 2, 1) and the edit (0, 0, 8, −2) preserve the first two vectors. The updated leading eigenvalues are 10 and 7, while a solver confined to those two vectors sees 7 and 6. The reduced calculation includes the changing directions. If the enclosure is inconclusive, the benchmark starts a new Lanczos solve with retained vectors, update directions and a small independent seed.

## Physical benchmark

The reference model has 256 unit masses and 257 unit springs between fixed end walls. Its stiffness matrix has diagonal 2 and off-diagonal −1. Changing an interior spring by δ updates the matrix by δ(eᵢ−eᵢ₊₁)(eᵢ−eᵢ₊₁)ᵀ. The benchmark applies 60 localized load and unload scenarios at 12 positions, with one to three changed springs in each. The old snapshot stays fixed across these scenarios. The reported tolerances apply to eigenvalues, which are squared angular frequencies.

To exercise realistic retained residuals under a known error model, the test mixes each of the 12 highest analytical sine modes with a different lower mode through an angle of 0.025 radians. On the orthogonal complement, squared overlap with the top 12-mode space is at most sin²(0.025). Thus a = 0 and b = λ₁₃ + (λ₁ − λ₁₃) sin²(0.025) are valid. A production implementation needs its own verified complementary bounds.

The reduced dimension never exceeds 27. All **120 reference eigenvalues** fell inside the reported intervals. An independent tridiagonal solver checks their numerical values. An additional Sturm sequence check uses arbitrary-precision integer arithmetic on the exact spring constants to verify all **240 lower and upper bounds** at their actual binary64 values.

| Absolute error allowed for each midpoint | Edits accepted directly | Edits sent to Lanczos | Matrix-vector products in fallback |
|---:|---:|---:|---:|
| 0.0001 | 0 | 60 | 57,505 |
| 0.001 | 7 | 53 | 48,060 |
| 0.01 | 12 | 48 | 41,509 |
| 0.05 | 12 | 48 | 41,509 |
| 0.2 | 36 | 24 | 17,540 |

Solving every edit afresh took 63,720 matrix-vector products from the same seeded cold start, or 57,505 from the updated warm start. A direct acceptance requires both interval widths to be at most twice the specified tolerance. The fallback eigensolver uses a common tight 10⁻¹⁰ relative tolerance to provide a reference-quality result in every rejected case. Counts measure matrix-vector products and exclude local QR, small eigensolves, stored-product preparation and certification overhead. They do not measure an end-to-end speedup.

For an explicit centered time integrator, the scalar vibration mode with squared frequency λ obeys a recurrence with characteristic polynomial z² − (2−h²λ)z + 1. The interior of its stability region is 0 < h²λ < 4. With all springs positive and ends fixed, checking the upper end requires only the largest eigenvalue. At time step **0.95**, the intervals alone classified 36 edits inside and 12 outside the stability region; the other 12 required fallback. At time step 1.0, they certified 57 outside and left 3 inconclusive. The script compares the certified bounds to the exact rational thresholds and sends boundary equalities to fallback.

The implementation uses floating-point eigensolvers with a numerical reporting allowance. In the benchmark, the separate exact Sturm audit certifies each returned endpoint for the physical chain. Other floating-point inputs need their own validated rounding/error analysis for machine-certified enclosures. Eigensolver iteration counts can vary with numerical library and platform.

## Sources and replay

Wu and Simon describe thick restart for a fixed eigenproblem. Recycling information across different operators is a separate numerical method. Mitz, Sharon and Shkolnisky study rank-one updates from partial spectral data. The present certificate uses full old products for inexact retained directions, a two-sided bound on the unknown complementary block, and arbitrary symmetric low-rank edits. The proof employs classical finite-dimensional spectral theory. [Wu and Simon](https://doi.org/10.1137/S0895479898334605) · [Mitz, Sharon and Shkolnisky](https://arxiv.org/abs/1710.02774)

From this directory, using a built Mathlib project and Python with NumPy and SciPy, run

```sh
bash check.sh /path/to/built/lake/project
python benchmark/replay.py
```

The Lean script writes compiled artifacts to a new temporary directory. A second argument selects a reusable directory. The pinned run used Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The benchmark ran with Python 3.13.12, NumPy 2.4.4 and SciPy 1.17.1. Its default output goes to the terminal; `--output FILE` saves it. The checked-in comparison is `benchmark/results.json` and requires no download.

The official-format statement and proof are in `statements/mo-163537.lean` and `proofs/mo-163537.lean`. `Reduction.lean` covers the small subspace and the stale Krylov example in general form. Regenerate the official JSON verdicts with a built pinned Git checkout and the upstream checker sources using

```sh
bash project_check.sh /path/to/built/lake/project /path/to/open-math-agents
```
