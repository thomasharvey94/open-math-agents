# Continuous scan probabilities from finite integer counts

Let a homogeneous Poisson process of rate λ be observed for time T. The scan looks for exactly n arrivals in at least one window (s,s+τ] contained in [0,T]. Let k denote the total number of arrivals.

For T=H·d and τ=W·d, choose a word c of length k with letters in {0,…,H−1}. At position i, starting at zero, put an integer arrival time at (k+1)cᵢ+i+1. Count the word as successful if a window of integer width (k+1)W in a horizon of (k+1)H hits n. Candidate starts are zero, each integer arrival and each arrival minus the integer window width. Good(H,W,n,k) is the number of successful words.

| Kernel-checked result | Source |
| --- | --- |
| Uniform arrival times split into independent cell labels and within-cell phases. | [CellLaw](CellLaw.lean) |
| The phases are almost surely interior and distinct. | [PhaseLaw](PhaseLaw.lean) |
| Sorting phases and replacing them by their ranks preserves the number of successful assignments. | [WordCount](WordCount.lean) · [Grid](../grid/Grid.lean) |
| Given k arrivals, the probability of a scan hit is Good(H,W,n,k)/Hᵏ, at any time unit d>0. | [IntegerScan](IntegerScan.lean) · [ExecutableProbability](ExecutableProbability.lean) |
| The unconditional probability is the Poisson-weighted sum of those same fractions. A finite executable rational calculation encloses it, with a geometric bound on the omitted counts. | [Full series](ExecutableProbability.lean) · [Certified enclosure](ScanEnclosure.lean) |
| For 12 arrivals in one hour the probability of some half-hour containing exactly 10 is 155/1024. | [Enumeration](Twelve.lean) · [Continuous probability](QueueExample.lean) |
| At a rate of 12/hour with a random one-hour total, some half-hour contains exactly 10 with probability in [0.290991814397, 0.290991814399]. The kernel checks 44 dynamic-programming tables and the omitted Poisson mass. | [Word recurrence](TwoStripDP.lean) · [Table correctness](DPTable.lean) · [Numeric certificate](QueueRate.lean) |
| For every 0<τ<T, rounding the width down on finer uniform grids gives conditional probabilities tending to the actual probability. | [WidthContinuity](WidthContinuity.lean) |
| For every real interior width, rounding down on a grid of m+1 cells **and** retaining at most m arrivals yields a finite sum converging to the unconditional probability. | [ArbitraryWidth](ArbitraryWidth.lean) |
| For mean μ=λT, changing the width from a to b changes the unconditional probability by at most (2μ+μ²)(b−a)/T for 0<a≤b<T. | [RateWidthError](RateWidthError.lean) |

The reference word count takes Hᵏ assignments at total k. The [Python determinant method](../general/README.md) computes the same scan probabilities much faster for many inputs; its derivation and independent checks accompany the code.

Run `python3 check_lean.py /path/to/built/mathlib-project` from the package root to replay the formal results with the pinned Lean and Mathlib environment. The [project-format proof](../formal/proofs/mo-360554.lean) targets the separate mixture statement proposed by @jaredwilder in [PR #110898](https://github.com/lefttosolve2/open-math-agents/pull/110898).
