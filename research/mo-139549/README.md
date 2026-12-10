# Estimating vertex count from local discoveries

A data-catalog administrator can start at one record and follow links to discover other records. If links can be inspected locally in both directions, an unbiased estimate of the size of its connected component is possible without always reading every record. The fair-coin estimator in AndrewG179’s statement takes fewer than two distinct record inspections in expectation. Its variance grows exponentially. The alternative below uses an even smaller expected number of inspections and has lower variance for all component sizes of eight or more. Both can still be expensive when a precise estimate is required.

## What the Lean result proves

Keep a set of discovered vertices, starting with one seed. Cache the neighbors of each vertex as it is discovered. Each next discovery may use any edge from the discovered set to its complement. To reach that edge, the explorer can travel through the already-discovered connected set. This is a frontier exploration with a random stopping decision. A simple random walk that chooses a neighbor uniformly at every step has a different law.

On a finite connected graph, a discovery order exists, and any maximal discovery order visits every vertex once as a new discovery. With a fair coin deciding whether to continue before each possible next discovery, add 1 for the seed, 2 for the second vertex if reached, 4 for the third, and so on. The resulting finite probability law sums to one and its mean equals the number of vertices. The Lean proof verifies this for every finite connected simple graph, starting vertex and admissible discovery order. It proves AndrewG179’s [statement in PR #169130](https://github.com/lefttosolve2/open-math-agents/pull/169130) at revision `659e98733719dbcf093d036134b53254f992f590`. The [original question and earlier answers](https://mathoverflow.net/questions/139549) discuss Knuth’s tree estimator, random-walk returns, and limits on subgraph exploration.

## A different stopping schedule

Let N denote the unknown component size. Choose positive, nonincreasing survival probabilities qᵢ for reaching the i-th distinct vertex, with q₁ = 1. After discovery i, continue with probability qᵢ₊₁/qᵢ if another discovery is possible. These probabilities depend only on the discovery count. Add 1/qᵢ on reaching i. Its expected contribution is exactly one for every i ≤ N. The finite-sample distribution uses probability qᵢ − qᵢ₊₁ to stop at i < N and qₙ to reach the last discovery.

The alternative uses q₁ = 1 and qᵢ = 1/[i(i−1)] for i ≥ 2. Continue from the seed with probability 1/2. At discovery i ≥ 2, continue with probability (i−1)/(i+1). It needs neither an estimate nor an upper bound on N. A positive chance of exploring the whole connected component remains.

| Quantity | Fair coin | Alternative |
|---|---:|---:|
| Expected distinct vertices inspected | 2 − 2¹⁻ᴺ | 2 − 1/N |
| Mean estimate | N | N |
| Variance | 3·2ᴺ − N² − 2N − 3 | (N−1)(N³+N²−6N+6)/6 |

The alternative saves expected discoveries starting at N = 3. It has higher variance at N = 3 through 7 and strictly lower variance at every N ≥ 8. For example, at N = 20 the respective variances are 3,145,285 and 26,239. The minimum numbers of independent runs to achieve a relative root-mean-square error of 10% are 786,322 and 6,560. A complete enumeration needs only 20 distinct record inspections on this example. For an operator who must budget for accuracy, that comparison is more informative than per-run cost alone.

The cost model counts discovery inspections. If the explorer must move along edges, depth-first search with cached neighbor lists traverses each discovery-tree edge at most twice prior to the last discovery. Thus a run with K discoveries takes at most 2(K−1) edge traversals if it stops at that discovery, in addition to reading K neighbor lists. Enumerating a long neighbor list can dominate either count. This bound uses a depth-first ordering; an arbitrary frontier policy can incur longer travel. The formulas also assume that the graph is stable across independent repeats.

## Derivation and independent replay

Write Iᵢ for the indicator of reaching i. Then Y = Σ Iᵢ/qᵢ. For i < j, IᵢIⱼ = Iⱼ, so the second moment satisfies

    E[Y²] = Σ (2N−2i+1)/qᵢ,   i = 1,…,N.

Summing the survival probabilities gives expected discoveries. The formulas in the table follow by substitution. For the strict variance comparison let g(N) be fair variance minus alternative variance. Then g(8) = 62 and for N ≥ 8,

    6[g(N+1) − 2g(N)] = (N−1)²(N²−2N−12) > 0.

The general finite-law unbiasedness argument and the exact work and moment identities are formalized separately in `DiscoveryWeights.lean`. Run `python discovery_cost.py` for an independent exact-arithmetic replay that enumerates every possible stopping point for each N from 1 through 80. Run `bash check.sh /path/to/pinned/mathlib/project` for the graph theorem and `bash check_weights.sh /path/to/pinned/mathlib/project` for the sampling formulas.
