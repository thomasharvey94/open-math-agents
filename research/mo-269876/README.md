# What a signal-quality transition table can validate

For [MathOverflow 269876](https://mathoverflow.net/questions/269876), a 16-state table can answer “what will the next reading be?” if the signal is time-homogeneous Markov and the logging gaps are independent, identically distributed, and independent of its evolution. To predict a particular elapsed time, keep the timestamps. Matching the histogram produced from the same transition counts provides little evidence that the observed states have only one step of memory.

The posted answer correctly notes that different physical intervals can have different transition matrices. [Israel, Rosenthal and Wei](https://doi.org/10.1111/1467-9965.00114) discuss deriving a generator from empirical transition matrices. The result here distinguishes the next-reading model, explains the training-histogram artifact, and gives a check for higher-order dependence. The example is synthetic. The question includes no six-month trace on which to run that check.

## Sampling at random intervals

Write K(t) for the conditional transition matrix over elapsed time t. If the gap law is μ and the sampling assumptions above hold, the next-reading matrix is

    Pᵢⱼ = ∫ K(t)ᵢⱼ μ(dt).

Given an initial state and a sequence of future readings, integrating the conditional product of transition probabilities over the product gap law gives exactly the product of the corresponding entries of P. Its rows sum to one. A pooled count Nᵢⱼ/Nᵢ estimates this observation-index transition probability for visited rows. Consistency additionally needs repeated visits and the usual homogeneous-chain law of large numbers; a small or unvisited row supplies little or no information. Marginal visit frequencies describe occupation at readings. They need not describe the initial-state law, and represent equilibrium frequencies only under suitable stationarity or ergodicity assumptions.

In the [worked physical-clock example](clock.md), two schedules have the same mean gap, but the probability that service is good at the two-unit deadline is 60% while the probability at the next reading is 55%. A threshold between those values leads to different decisions.

The [finite-sample likelihood proof](Likelihood.lean) supplies a second justification for fitting row frequencies. Given the starting state, the likelihood factors into one multinomial term per transition origin. The observed row proportions maximize each term over every possible stochastic row, including at the boundary. An unvisited row contributes a factor of one regardless of its entries. Maximizing this training likelihood and testing whether the model describes the data are separate statistical questions.

Random gaps alone do not guarantee an observation-index Markov chain. For example, let a physical process use the deterministic transition x↦x+1 modulo 16 at each tick, with its starting state uniform. Independently choose gaps of one or two ticks via a stationary two-state Markov chain that repeats its last gap with probability 3/4. The current observed state alone gives no information about the previous gap, so its next increment is 1 or 2 with equal probability. The two most recent readings reveal the previous gap and raise its repeat probability to 3/4. Retaining the last gap, or the relevant scheduler state, resolves this specific memory effect.

## Why a matching histogram can occur automatically

For a trace x₀,…,x_N with N>0, let h be the frequency vector of the N transition origins, and let P̂ be the row-normalized transition counts, completing any empty row with a self-loop. A one-step prediction from h reproduces the histogram of transition *destinations*; consequently

    hP̂ − h = (e_{x_N}−e_{x₀})/N.

Its total-variation distance from h is zero for a closed trace and exactly 1/N otherwise, for **every** sequence. This only guarantees a one-step comparison. On a closed trace h is stationary for P̂ and therefore all its model iterates have that same distribution. A histogram calculated on all N+1 readings differs from h by at most 1/(N+1). Order and timestamps can carry predictive information that a histogram ignores.

## A test that accounts for fitting the transition table

Under any homogeneous first-order Markov kernel, all paths with the same starting state and the same directed transition counts have the same probability. For counts Nᵢⱼ their common path likelihood given the start is ∏ᵢⱼ Pᵢⱼ^Nᵢⱼ. Conditional on these counts, the exact null probability of any pre-specified event is its share of the compatible paths. This is the conditional testing principle of [Besag and Mondal, *Exact Goodness-of-Fit Tests for Markov Chains*](https://doi.org/10.1111/biom.12009).

[The diagnostic](diagnostic.py) fixes one score: the total number of correctly predicted next readings if each pair (previous,current) predicts its most frequent successor in that trace. Ties between maximizing successors leave this score unchanged. For a closed trace, add the one wraparound triple so all transition origins contribute. Refit the lookup table on each conditional reference trace. The test asks whether the observed two-reading predictability is unusually large even after the reference paths receive the same opportunity to discover a pattern.

For a transparent 16-state example, start in state 0 and visit the 15 other states in order, returning to 0 after each visit. Repeat this pattern once. There are 61 readings and the empirical origin histogram is exactly stationary for the fitted first-order chain. Every center-to-leaf transition occurs twice. Conditional on the transition counts and initial state, every arrangement of the 30 leaf visits with two visits per leaf is equally likely. The reference set therefore has 30!/(2!)¹⁵ elements.

The observed score is the largest possible. A reference trace attains this score exactly when each preceding leaf determines the next leaf in the cyclic sequence. Since every leaf occurs and the cyclic path traverses them all, this successor map must be one cycle through all 15 leaves; the first 15 leaves form a permutation and the second 15 repeat it. Exactly 15! arrangements attain the maximum. The exact conditional upper-tail probability is therefore **1/6,190,283,353,629,375**, about 1.6154×10⁻¹⁶. This counts every maximally predictable ordering, not just one preselected cycle. The example was constructed to demonstrate power. If a real analyst selects a score after searching many diagnostics on the same trace, that search must be repeated on the reference traces or evaluated on fresh data. Failure to reject would not establish the Markov property.

For an observed trace run `python diagnostic.py --states 0,2,0,5,2,5,0 --draws 999`, replacing the states with readings in acquisition order. The script samples independent conditional reference paths by choosing each next vertex in proportion to its number of compatible continuations. It computes these counts using directed rooted spanning-tree determinants and the Euler-trail enumeration, dividing out permutations of parallel edges. [Whittle (1955)](https://doi.org/10.1111/j.2517-6161.1955.tb00197.x) gives the exact distribution of transition totals. The displayed Monte Carlo rank p-value counts ties conservatively. Run `python diagnostic.py` for the exact 61-reading example. [The replay check](check_diagnostic.py) compares the trail-counting method against enumeration of all 2,187 possible seven-reading sequences on three states. The score tests transition order in reading time and can detect several departures, including changes in logging or dynamics. It cannot identify which departure caused a rejection.

[The Lean statement](statements/mo-269876.lean) and [proof](proofs/mo-269876.lean) cover the product gap law and pooled kernel, the exact histogram and total-variation identities, and the conditional probability formula for arbitrary finite alphabets, sample lengths and test events. The combinatorial count for the witness and the numerical reference-trace sampler are supplied separately.

Contributor: thomasharvey94.
