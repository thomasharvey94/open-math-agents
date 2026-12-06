# Applied Lean proofs and examples, 6 December 2026

[Download the proof sources, data and examples](Applied-Mathematics-2026-12-06.zip)

Two proofs were submitted to Left to Solve under **thomasharvey94**, against unchanged statements proposed by **AndrewG179**. Each passed the local project checker under Lean 4.33.1. The upstream pull request records the review status. [Submission #212028](https://github.com/lefttosolve2/open-math-agents/pull/212028)

| Application | What the example lets a user check |
| --- | --- |
| Instrument calibration | On a six-reading natural cubic spline, a regular grid amplifies worst-case error by exactly 28/19. A small change in sampling positions reduces that factor to about 1.424658. The example certifies the best of 625 specified layouts. |
| Camera and robot calibration | Tiny rotations can leave the axis ambiguous by at least 45°. An individual measurement can still certify its axis when its residual is small enough relative to the measured rotation. A synthetic 14.219° rotation with entries rounded to two decimals certifies an axis error below 4.97°. |
| Dispatch and scheduling | For an additive one-to-one assignment, dual prices and the smallest unused-edge slack certify how far costs may change before a competing schedule can win. Exact enumeration and Lean agree on a threshold of 3 cost units in the example. |
| Spatial covariance | A residual and a certified separation from the rest of a finite spectrum bound how much of an approximate mode lies outside its intended eigenspace. The example includes repeated eigenvalues. |
| Irregularly timed signal processing | An exact convolution can compute every shift's Hamming distance in one call. An independent sample-by-sample oracle checks a batched algorithm on signed events, fractional times and 430 generated fixtures. The unrestricted near-linear complexity question remains open. |

Each folder in the archive includes a README identifying its model assumptions and the scope of its Lean and numerical checks. The assignment and covariance work credits related results from DeepMind's PaperLib. The accompanying search note records the exact version considered and how to distinguish a published lemma from an open problem in the same paper. [PaperLib](https://github.com/google-deepmind/formal-papers)
