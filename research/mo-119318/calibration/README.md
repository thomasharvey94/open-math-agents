# Qualifying an ordered detector on unseen examples

A detector designer can set a false-alarm limit before opening the test labels. This example controls the fraction of false calls among the 405 background examples held out for each digit. It also gives a sampling plan for a separate prospective test of a future population.

## A finite, randomly split inventory

Fix a ranking using separate training data. Fix a pool of background examples, then randomly assign exactly $m$ to calibration and $n$ to the holdout, with every split equally likely. The rule takes the longest prefix of whole ranked bins that triggers at most $r$ calibration calls. Ties can be put in a fixed order independent of the split. Let $k$ be the ceiling of the desired rate times $n$. Reaching $k$ holdout calls violates a strict rate limit.

If any eligible prefix violates the target, the first $r+k$ individual ranks include at most $r$ calibration labels. To see this, compare that prefix with rank $r+k$. A longer prefix already contains at most $r$ calibration labels. A shorter one contains at least $k$ holdout labels, all still present at rank $r+k$. Under a uniform split the number of calibration labels at this rank is hypergeometric. Consequently the failure probability is bounded by

$$
\frac{\sum_{j=0}^r {m\choose j}{n\choose r+k-j}}{{m+n\choose r+k}}.
$$

The bound is exact when every rank can be selected separately. Taking whole tied bins can make it conservative. The argument allows the selected prefix length to depend on the observed calibration labels.

The handwritten-digit replay uses 84 training images and 90 later images per label from the scikit-learn copy of the UCI optical digits data. Each one-versus-rest task randomly splits its 810 background examples into two pools of 405. The 90 positives for that digit measure sensitivity. Training freezes 24 score bins and their order. For a strict 5% held-out ceiling, $k=21$. With $r=6$ the single-task failure bound is approximately 0.002576450. Allowing seven raises it to approximately 0.005547179. The union bound across ten tasks therefore guarantees at least **97.4235%** simultaneous coverage for the six-call rule, under the uniform-split design even when tasks share examples. [Dataset description](https://scikit-learn.org/stable/datasets/toy_dataset.html#optical-recognition-of-handwritten-digits-dataset)

| Calibration rule | Held-out positives accepted | Held-out false calls | Largest per-digit false count |
|---|---:|---:|---:|
| At most six false calibration calls | 667 / 900 | 21 / 4,050 | 9 / 405 |
| At most twenty false calibration calls | 730 / 900 | 35 / 4,050 | 13 / 405 |

Both rules happened to meet the observed 5% limit. The six-call rule supplies the predeclared simultaneous guarantee at a cost of 63 true calls in this replay. The pooled denominator counts digit-versus-background decisions, and some decisions concern the same image. [Exact results](result.json) · [Replay and exhaustive small-sample checks](finite_audit.py)

## A prospective population qualification

For independent draws from a deployment background with a fixed mixture, there is a separate population calculation. Conditional on the independently trained bin order, take the shortest whole-bin prefix with population false-call probability at least the design limit $p$. If no such prefix exists, the detector is safe at every threshold. Otherwise, a violating chosen prefix must include this deterministic prefix. Its count in $m$ independent draws has a binomial law with parameter at least $p$. A violating selection thus has probability at most the binomial lower tail through $r$ at $p$. This gives a frequentist confidence statement over the calibration draw. It concerns the underlying rate, while an individual finite future batch also has sampling variation.

For ten detectors, a 5% population rate limit and 95% simultaneous confidence, **405 independent calibration backgrounds per detector allow nine false calibration calls**. If deployment prevalence may change arbitrarily among the other nine digit classes, a designer can instead control each of the 90 ordered target/competitor rates. Every mixture is a weighted average of these conditional rates. With zero allowed calls, **147 independent samples per competitor class** support that stronger test. Each class sample can be scored by all nine other detectors, so ten classes require 1,470 sampled images, assuming the class-conditional distributions stay representative. If three calls are allowed per pair, the corresponding requirement is 271 samples per class. Dependence between detector scores on the same item is allowed by the union bound. The archived digits replay uses a finite stratified inventory; these population figures are prospective sample sizes.

Run `python -I finite_audit.py` with NumPy and scikit-learn to replay the finite study. Run `python -I population.py` with Python's standard library to reproduce the independent-sample design table and verify the binomial calculations against explicit enumeration. [Sample-size calculation](population.py)

The [Lean proof](RankAudit.lean) verifies the crossing implication, finite-set counting identity, singleton-prefix sharpness and the exact six-versus-seven comparison. Reproduce with the project’s pinned Mathlib build using [the checker](check.sh).
