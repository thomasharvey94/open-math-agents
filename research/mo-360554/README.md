# How often does a sliding window contain exactly n arrivals?

This calculation addresses Hans's question about a homogeneous Poisson counting process. Choose the observation horizon T, window width τ, and target count n in advance. The algorithm gives the probability that **at least one** start s in [0,T−τ] has exactly n arrivals in (s,s+τ]. It also calculates the conditional probability given the number of arrivals observed over the entire horizon. [MathOverflow question and earlier answers](https://mathoverflow.net/questions/360554/poisson-counting-process-subinterval-distribution) · [Left to Solve problem](https://lefttosolve.com/p/mo-360554)

For commensurable lengths T=H·d and τ=W·d, with H and W positive integers and d>0, the probability given k arrivals is an **exact rational number**, Good(H,W,n,k)/Hᵏ. Good counts successful words of length k over H cell labels. Lean checks the equality in the continuous arrival model, the integer algorithm for Good and the Poisson-weighted series for the unconditional probability. The Python determinant evaluator avoids enumerating all Hᵏ words. [Formal probability series](continuous/ExecutableProbability.lean) · [Integer algorithm](continuous/IntegerScan.lean)

## Queue-monitoring examples

Suppose a service desk models arrivals at a constant 12 per hour with independent increments. Scanning for a count after seeing the data changes the probability substantially.

| Event | One window chosen in advance | Any window in the stated horizon |
| --- | ---: | ---: |
| Exactly 10 arrivals in 30 minutes, during one hour | 4.1303% | 29.0992% |
| No arrivals in 30 minutes, during an eight-hour shift | 0.2479% | 20.4581% |

The examples are hypothetical. The probabilities quantify chance variation under the specified model. They can help an analyst decide how much weight to give a busy or quiet interval found by inspecting the entire record. A changing arrival rate, dependence between arrivals, rounding of timestamps or choosing the window width after inspecting the data can change the calibration.

Run from this directory with Python 3.10 or later. The calculations use the standard library. Inputs below are in hours.

```sh
python general/poisson_scan.py 1 1/2 12 10 --places 14
python general/poisson_scan.py 8 1/2 12 0 --places 14
python check_oracles.py
python -m unittest discover -s general
```

The first command encloses the probability in [0.29099181439734, 0.29099181439831]. The second gives [0.20458086612636, 0.20458086612694]. Displayed endpoints are rounded outwards. The general evaluator also exposes `conditional_hit_probability(horizon, window, count, arrivals)`, which returns an exact fraction for rational time inputs. Conditioning on the shift total removes the unknown constant rate.

The Lean kernel independently certifies **[0.290991814397, 0.290991814399]** for the first example, directly against the continuous Poisson measure. A dynamic program counts hitting patterns grouped by their number of left-strip labels. It certifies 44 tables, one for each possible total from 0 through 43 arrivals, and bounds the rest of the Poisson series. Regenerate the table witnesses with `python queue_certificate.py`. [Continuous probability certificate](continuous/QueueRate.lean) · [Verified dynamic program](continuous/DPTable.lean)

For example, if the one-hour total is known to be exactly 12, the scanned probability of finding exactly 10 in half an hour is **155/1024** (15.14%). For a prespecified half-hour the conditional probability is **33/2048** (1.61%). These conditional results answer a different question from one specified by an average rate of 12. In the library call, use `conditional_hit_probability(1, "1/2", 10, 12)`. The first probability is also proved directly from the continuous model in Lean. [Exact queue example](continuous/QueueExample.lean)

## Historical data check

The R `boot` package records dates of 191 UK coal-mine explosions with ten or more fatalities. Taking the complete round century [1860,1960) inside the documented record leaves 164 recorded events. The longest gap, including gaps at the observation boundaries, was **6.47775 years** between events recorded in 1951 and 1957. [Data documentation](https://vincentarelbundock.github.io/Rdatasets/doc/boot/coal.html)

Under a constant-rate Poisson model conditioned on 164 events, the chance of a gap **at least this long anywhere in those 100 years** is **0.28006%**. Moving the threshold two days in either direction gives 0.27739% to 0.28277%. The calculation provides an example of checking a constant-rate assumption on a historical record. The horizon is an illustrative choice, and the event dates alone do not establish the cause of the change in frequency. Recall that the conditional test needs no fitted rate. [Reproducible calculation](historical_example.py) · [Original data reference](https://doi.org/10.1093/biomet/66.1.191)

```sh
python historical_example.py --fetch
```

The script verifies the downloaded CSV against the SHA-256 digest used for this example. It also accepts `--csv path/to/coal.csv` for an offline replay.

## General calculation

Given a total of k arrivals, their unordered times are independent uniform points on [0,T]. With probability one, shifting the window changes its count by one at a time. It misses n exactly when all windows have fewer than n arrivals or all windows have more than n arrivals. Splitting time into strips of width τ turns each alternative into an ordering constraint on the partial counts in neighboring strips. The general evaluator computes the corresponding volumes with integer determinants. A shorter last strip is included. [Derivation and computational limits](general/README.md)

Weight the resulting rational conditional probabilities by the Poisson probabilities for k=0,1,…. The code sums positive unnormalized weights up to K and encloses the remaining mass by a geometric series. If S is the accumulated weight, H the accumulated hit weight, and U an upper bound on the omitted weight, the probability lies between H/(S+U) and (H+U)/(S+U). This avoids both floating-point cancellation and the need to approximate a normalizing exponential. Large counts and many strips can make determinant enumeration expensive.

## Independent checks

**Reflection when τ ≤ T ≤ 2τ.** Every window contains a common central interval of length 2τ−T. The two fringes each have length T−τ. Given m core arrivals and k fringe arrivals, order the latter by their offsets within their fringe. Their left/right labels give a uniform binary word. If a labels are left, the fringe count starts at a and finishes at k−a. It drops by one at a left label and rises by one at a right label.

For a target j=n−m in [0,k], paths whose endpoints straddle j all visit j. If both endpoints are on the same side, reflect the portion up to the first visit across j. This gives a bijection with paths from 2j−a to k−a in k steps. There are binom(k,j) such paths. Summing over a and setting b=min(j,k−j), the number of hitting words is

```text
2 * sum(binom(k,a), a=0,...,b-1) + (k-2b+1) * binom(k,b).
```

It is zero for j outside [0,k]. The implementation conditions on the total number of points and sums over the choice of core points. It also covers T=τ and T=2τ. [Reflection evaluator](short_horizon.py)

**An empty interval over any horizon.** Given k arrivals, the k+1 gaps, including those against both endpoints, are uniform on the spacing simplex. An empty window exists when a gap exceeds τ, up to probability-zero boundary events for k>0. Inclusion–exclusion on these gaps gives a finite sum. Averaging over the Poisson count, put y=exp(−λτ) and aⱼ=λ(T−jτ). The probability is

```text
sum over 1 ≤ j ≤ floor(T/τ) of
  (−1)^(j+1) * y^j * ( aⱼ^j/j! + aⱼ^(j−1)/(j−1)! ).
```

This follows by splitting binom(k+1,j) into binom(k,j) and binom(k,j−1) before taking the Poisson expectation. Use the convention 0⁰=1. The implementation encloses y with positive rational Taylor sums and propagates the interval through the alternating sum. [Empty-window evaluator](empty_window.py)

**Direct enumeration.** For integer T and τ, order uniform points by their fractional parts. Their integer parts in that order are independent, uniformly distributed cell labels. Every window-count comparison depends only on these labels and the order. Small cases can therefore be checked exactly by exhaustive enumeration. The check also enumerates every binary word through length 11 against the reflection formula. [Independent checks](check_oracles.py)

**Nonzero targets.** Additional checks use order statistics and uniform spacings. They include 107 exact comparisons, with the probability of a miss as small as 1430/8¹⁶. [Formulas, derivations and prior literature](review/nonzero-oracles.md) · [Checks](review/check_nonzero.py)

## Rare counts over a long shift

At an average of eight arrivals per hour, the probability of finding at least one half-hour with **exactly 15** arrivals in an 8¼-hour record lies in **[0.258526%, 0.258886%]** (outward rounded). The following command uses exact local calculations on horizons of at most three window widths, including the final partial block.

```sh
python long_horizon.py 33/4 1/2 8 15
```

To obtain the bound, split the allowed start times into groups of length τ and a possible shorter last group. Let Eᵢ mean a hit somewhere in group i. Nonadjacent groups depend on disjoint Poisson increments and are independent, up to null endpoint events. Adjacent joint probabilities follow from the two marginals and the probability of their union, which requires a scan extending at most 3τ. The sum of marginal probabilities minus the sum of adjacent intersections bounds the hit probability above: on each realization it counts contiguous runs of groups that hit. Subtracting the remaining pairwise intersections gives the second Bonferroni lower bound. A separate lower bound uses every other full group. The output interval accounts for both the geometric truncation in the local integrals and the gap between the probability inequalities. For common events these bounds can be wide. [Long-horizon evaluator](long_horizon.py)

Using the probabilities of up to four consecutive groups hitting tightens the same 8¼-hour example to **[0.258617662722%, 0.258617678686%]**. The recurrence uses local scans of at most five window widths, bounds omitted terms by independence of alternating groups and rounds every step outwards. The derivation treats a fractional final group. [Rare-event evaluator and recurrence](rare/README.md)

```sh
python -m rare.rare_scan 33/4 1/2 8 15 --rank 4
python -m unittest discover -s rare
```

## Lean proof

For k arrivals, every possible count can be witnessed at start zero or at an admissible arrival time or arrival time minus τ. The latest such candidate at or before a given start has exactly the same included arrivals. This statement also handles coincident arrivals and endpoint ties. The finite description then proves measurability and the exact Poisson mixture in @jaredwilder's statement. The project checker accepted the proof locally using the pinned Lean 4.33.1 environment, with the standard three permitted axioms. [Project-format proof](formal/proofs/mo-360554.lean) · [Checker verdict](formal/proof-verdict.json) · [Independent, self-contained Lean file](formal/Scan.lean)

Lean also verified the geometric bound on the omitted Poisson tail for arbitrary conditional hit probabilities in [0,1]. Another certificate proves the continuous-to-discrete scan equivalence for two equal-width strips with distinct ordered phases. Its enumeration gives 620 of 4,096 words that hit 10, and 66 of 4,096 that start at 10. Treating the words as equally likely follows by conditioning independent uniform points on the order of their phase offsets. The determinant derivation is supplied as mathematics and checked independently with exact arithmetic. [Poisson tail proof](certification/PoissonTruncation.lean) · [Two-strip certificate](formal/PhaseWords.lean)

The full probability proof begins by splitting each uniform arrival time into an independent uniform cell label and a continuous offset. Almost surely, the offsets are distinct and interior to their cells. Sorting them permutes the cell assignments bijectively. Replacing the offsets by their canonical ranks preserves all window hits, giving a finite count, and positive time scaling transfers the result to any commensurable horizon and width. [Cell distribution](continuous/CellLaw.lean) · [Grid invariance](grid/Grid.lean) · [Uniform word count](continuous/ScanProbability.lean) · [Time scaling](continuous/ScaleProbability.lean)

The kernel also proves an end-to-end bound for the unconditional probability. The executable Lean function takes a rational mean, the integer horizon and window, the target, and a Poisson count cutoff. Its two rational endpoints enclose the continuous probability when the geometric tail applies. For example, with T=2, τ=1, λ=1/2, n=2 and cutoff 5, the kernel checked the interval [2556/11743, 2563/11743]. The conditional probability is continuous in the window width on (0,T). For **every real interior width**, rounding down on a grid of m+1 cells and retaining at most m arrivals gives a finite approximation converging to the unconditional probability as m increases. [Executable enclosure and example](continuous/ScanEnclosure.lean) · [Conditional continuity](continuous/WidthContinuity.lean) · [All-width finite approximation](continuous/ArbitraryWidth.lean)

To check all Lean files, put Lean 4.33.1 and Lake on the path and run `python3 check_lean.py /path/to/built/mathlib-project`. The project used Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The included copy of the proposed upstream statement has its original single proof placeholder. The proof of that statement is in the separate project-format proof file.

## Recorded timestamps and uncertainty in the window width

For a fixed record it is possible to recover **all widths** that can hit the target, with no grid search. Sort the arrivals, dropping any at time zero since the left edge is open. For a block of n consecutive arrivals, write p for the preceding time (or zero), f and l for its first and last arrivals, and b for the following time (or T). Ties that would split a group of identical timestamps make that block impossible. Every remaining block gives the interval of widths (l−f, b−p), including the right endpoint only if there is no following arrival. To see this, choose the start at max(p,l−τ); it must be strictly before f, and its window must end strictly before any following arrival. For n=0 use the gaps and the same convention at the right boundary. The implementation unions the intervals and preserves any excluded endpoints. [Observed-trace calculation](observed_windows.py)

In a Poisson model, changing the width from a to b in the interior 0<a≤b<T can change a hit only if [a,b] contains a distance between two arrivals or between an arrival and a recording boundary. Conditional on k arrivals, the expected number of such distances in that band is

```text
(b−a) [ 2k/T + k(k−1)(T−(a+b)/2)/T² ].
```

The pair term uses the triangular density of the absolute difference of two independent uniform arrival times. The endpoint term uses their uniform marginal density. Bounding the probability of at least one such distance by its expected count gives a conservative error bound for **every** target n. Without conditioning, use (b−a)[2λ + λ²(T−(a+b)/2)]. This lets a user transfer the rational-input probability enclosure to an interior window width known only within a rational interval. T=τ is handled separately by the single-window formula. The test suite checks the observed-trace endpoint conventions on 6,048 cases, including ties.

Lean independently verifies a uniform bound (2μ+μ²)(b−a)/T with μ=λT. It uses a uniform density bound on each difference, sums over distinct ordered pairs, and averages the conditional result with the first two Poisson factorial moments. Combined with the rational enclosure at a nearby grid width, this gives an explicit error allowance for rounded widths. [Conditional error proof](continuous/WidthError.lean) · [Unconditional error proof](continuous/RateWidthError.lean)

For small observed totals there is an exact alternative. On each range q<T/τ<q+1 the conditional probability is a polynomial of degree at most k in p=(q+1)(1−qτ/T). Write T=qτ+r. Split each strip at offset r. The early portions have total length (q+1)r, so the number b of early arrivals has distribution Binomial(k,p). Conditional on b, the b early arrivals have independent uniform strip labels from 0 to q; the other k−b labels range from 0 to q−1. Within each portion type, sorting by phase leaves its strip labels independent and uniform. The fraction of label words hitting the target is therefore a rational Bernstein coefficient independent of r.

To compute that coefficient, map the within-strip offsets 0,r,τ monotonically to 0,1,2, extending by translation on each strip. A shift by τ becomes a shift by 2, so this change of time preserves every scan. Choosing distinct, equally spaced representative phases within each portion now suffices. Mixing the coefficients with the binomial weights gives the polynomial at any real interior width. Its range on a rational interval can be enclosed by de Casteljau subdivision, including where the probability is nonmonotone. [Implementation](piecewise.py)

For example, with four arrivals in a unit horizon, target three, and τ=√2−1, the five coefficients (from b=0 through 4) are 7/8, 5/6, 7/9, 19/27 and 50/81. Substitution gives the exact probability **442−312√2**, approximately 0.765369. The implementation was checked against the determinant at 180 rational parameter and target combinations.

## Prior work and scope

Iosif Pinelis described the event in terms of successive arrival times and inclusion–exclusion. The proposed project statement by @jaredwilder expresses the answer as a Poisson mixture of finite-dimensional probabilities. This package supplies an executable evaluation, exact conditional values, and probability enclosures. Scan-statistic distribution calculations have a substantial prior literature. [MathOverflow answer](https://mathoverflow.net/a/361072) · [Formal statement PR #110898](https://github.com/lefttosolve2/open-math-agents/pull/110898) · [Naus on scan statistics](https://doi.org/10.1080/01621459.1982.10477783)
