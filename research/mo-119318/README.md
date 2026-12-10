# Which measurements should trigger a signal detection?

Under the source's strictly less-than false-alarm budget, an optimal deterministic region generally does not exist for continuous sensors. For a point-mass-free regular background distribution, a feasible region is optimal exactly when it already detects the target with probability one. Two distinct Gaussian signals of the same positive variance never attain this strict optimum. A quantized receiver, however, has finitely many possible output codes and an optimal deterministic lookup table. The two models therefore call for different design decisions. [Source question](https://mathoverflow.net/questions/119318/soft-voronoi-cells-or-statistical-criterias)

## Continuous receiver

Fix the sent symbol $i$. Write $P$ for the conditional observation law given $i$ and $Q$ for the equally weighted mixture of the other conditional laws. Sending a signal through independent additive noise gives exactly such conditional laws. A detector with acceptance set $D$ has power $P(D)$ and false-alarm probability $Q(D)$. The source optimizes each symbol separately. Simultaneous disjoint classification regions would impose an additional constraint.

Suppose $Q(D)<\epsilon$ and $P(D)<1$. In a second-countable Borel space there is a support point $x$ of the missed target mass on $D^c$. Assume $Q$ is outer regular and gives zero probability to each point, as it does for ordinary continuous signals on Euclidean space. An open neighborhood $U$ of $x$ can have $Q(U)$ smaller than the available slack. Yet $P(U\cap D^c)>0$. Adding that set to $D$ strictly increases power and preserves feasibility. Conversely, power one is a global maximum. It can be attained when, for example, the signal has support disjoint from the competing mixture. For nondegenerate Gaussians of common covariance, all shifted signal laws have strictly positive Lebesgue densities. If $P(D)=1$, then $Q(D)=1$ as well. Hence at any $0<\epsilon\le1$ there is no strict maximizer. Lean also establishes this specialization directly for two scalar Gaussian signals of any means.

One can still compute the limiting power. When $P$ and $Q$ each satisfy the regularity and point-mass conditions, the supremum under $Q(D)<\epsilon$ equals the supremum under $Q(D)\le\epsilon$, for $\epsilon>0$. If a closed-budget region saturates the constraint, reverse the support-point argument on $D$: remove a positive amount of $Q$ mass while losing arbitrarily little $P$ mass. This gives a deterministic, strictly feasible approximation.

For the closed constraint use the classical Neyman–Pearson rule. Against a common dominating measure, write the two densities as $p,q$. At threshold $k\ge0$, accept where $p>kq$ and reject where $p<kq$. Ties can supply the remaining budget through randomization, or by taking a measurable subset of the tie region of the required mass when it can be divided. The pointwise inequality $(v-u)(p-kq)\le0$ for any competing decision $0\le v\le1$ proves optimality at the false-alarm level of the threshold rule $u$. This statement also covers $q=0,p>0$. [Neyman and Pearson, 1933](https://doi.org/10.1098/rsta.1933.0009)

In the shared-covariance Gaussian case whiten the coordinates and put the target at the origin. With competitor means $a_j$, the inverse likelihood ratio is proportional to $\sum_j \exp(a_j\cdot x-\|a_j\|^2/2)$. The acceptance region is its sublevel set. With two competitors at $(1,0)$ and $(0,1)$ its boundary is $e^x+e^y=c$, a curved boundary. With one competitor it is a half-space. Prior public work described the Gaussian closed-budget cell geometry. The author's statement was withdrawn after review for answering part of the original question. A previous project board note also identified the ambiguities in the open-ended formulation. [Prior PR and mathematical comment](https://github.com/lefttosolve2/open-math-agents/pull/231795)

## Quantized receiver

Let code $j$ carry nonnegative integer signal mass $s_j$ and competing mass $a_j$, and let $A=\sum_j a_j>0$. Rationally tabulated laws can be cleared to integers separately. The strict constraint is exactly $\sum_{j\in D}a_j\le B$, where $B=\lceil\epsilon A\rceil-1$. Maximizing $\sum_{j\in D}s_j$ is deterministic 0/1 knapsack. For a code of cost $a$ and gain $s$, the optimum is the larger of skipping it and adding $s$ to the remaining optimum at capacity $B-a$, provided it fits. The kernel proof establishes both attainability and domination of every feasible subset at every capacity. The implementation removes dominated partial choices. Their omission preserves the optimum because future codes add the same costs and gains to either choice.

For any slope $k\ge0$ an independent certificate bounds the signal count by

$$kB+\sum_j\max(s_j-k a_j,0).$$

Select codes in decreasing signal-to-background ratio, including all positive signal with zero background. At the first code $r$ that would exceed capacity, a fractional inclusion $\theta$ saturates the budget. Taking $k=s_r/a_r$ attains the displayed upper bound. Rounding away that fraction yields a feasible deterministic prefix and loses at most $\theta s_r$ against any deterministic competitor. The exact knapsack may do better by skipping a large code. The program reports both the deterministic relaxation at integer capacity and the randomized supremum at the original real budget.

## Checks on simulated and measured signals

**Quantized telemetry.** Four uniformly likely amplitude levels $-6,-2,2,6$ are transmitted through independent centered binomial noise with 12 trials at probability $1/2$. An ADC rounds down to bins of width two. Every conditional bin probability is rational; all $2^{13}=8192$ deterministic lookup tables are enumerated independently of the solver. The strictly feasible optimal decision for amplitude $-6$ at a 2.4% alarm budget accepts codes $-6,-5,-3$. It detects $2015/4096=49.19\%$ of target symbols and falsely accepts $143/6144=2.33\%$ of the competing mixture. Stopping at the first code that would overflow in likelihood-ratio order gives $793/2048=38.72\%$ detection. The 2.4% example was selected by sweeping budgets to expose an effect of quantization. The replay also reports the preselected 1% and 5% budgets for all four symbols.

**Optical character recognition.** The measured inputs are 64 integer pixel-block counts per handwritten digit from the UCI dataset by E. Alpaydin and C. Kaynak, distributed under CC BY 4.0. The replay uses the 1,797-record subset bundled with scikit-learn and chooses 174 records per digit with a fixed seed. For each digit it uses 84 examples to build centroids and fit a 12-by-2 quantizer of distance margin and target-centroid distance. The next 45 per digit determine the detector's calibration lookup table at a 5% alarm budget. The final 45 per digit are held out. The comparison detector uses the best calibrated single margin threshold on the same quantizer. Both rules see the same splits. [UCI dataset and license](https://doi.org/10.24432/C50P49) · [scikit-learn dataset documentation](https://scikit-learn.org/stable/modules/generated/sklearn.datasets.load_digits.html)

| Decision rule | Calibration target calls / 450 | Calibration false calls / 4,050 | Held-out target calls / 450 | Held-out false calls / 4,050 |
|---|---:|---:|---:|---:|
| Best deterministic quantized region | 381 | 53 | 369 | 47 |
| Best single margin threshold | 366 | 21 | 359 | 14 |

Across the ten target symbols, the optimized tables gained ten correct held-out calls and used 33 extra false calls relative to the simpler threshold. Each individual target had at most 20 false calls among 405 held-out competing observations. The exact optimality and false-alarm guarantee here apply to the calibration histograms. Held-out rates describe this image split. Decisions are one-versus-rest and may overlap; the 4,050 competing trials reuse the 450 same held-out images across their nine non-target detectors. The split is by image, with no claim of writer-independent validation. [Recorded measurements](benchmark-result.json)

## Reproduction

Python 3.10+, NumPy and scikit-learn suffice for the two benchmarks; the finite-law solver and its separate tests use only the Python standard library. Run these commands from this directory:

```sh
python -I test_detector.py
python -I benchmark.py
```

For another quantizer, call `detector.design(signal_counts, competing_counts, epsilon)` with aligned integer histograms. Use a rational budget such as `Fraction(3,125)` or the string `"0.024"`. The result returns accepted bin indices, exact false-alarm and detection probabilities, both upper bounds, and the number of partial choices kept at peak. The algorithm is pseudo-polynomial in the integer capacity. It retains at most $B+1$ partial choices after processing each bin.

The test compares 300 random rational instances against exhaustive enumeration, including strict-budget boundary cases, zero-cost codes, full-support capture, and a counterexample to deterministic likelihood ordering. The [statement](statements/mo-119318.lean) and [proof](proofs/mo-119318.lean) use the project's pinned Lean 4.33.1 FormalConjectures checkout. Supply the built project path, and, for the official-format checker, a problem-library checkout with its tools and data directories:

```sh
bash check.sh /path/to/built/formal-conjectures
bash project_check.sh /path/to/built/formal-conjectures /path/to/open-math-agents
```

The first command prints the solution's axiom audit. The second writes separate local checker verdicts. The placeholder in the statement is the problem library's convention. The proof supplies an independent term of the same type.

## False alarms on unseen data

The [finite calibration study](calibration/README.md) gives an exact predeclared guarantee on 405 held-out backgrounds per digit. A separate binomial calculation sizes a prospective qualification sample, including a design that tolerates any mixture of the nine competing digit classes.
