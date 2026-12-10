# Traffic traces from aggregate road occupancies

For a traffic engineer comparing signal timings over a five-minute window, the same observed traffic can imply different through journeys. This supplement constructs complete, integer-valued demand scenarios consistent with the observations, ranks them by explicit preferences, and supplies certificates of optimality. On a three-snapshot network with 22 observed vehicle-slots, exactly ten trips are necessary and sufficient. A separate two-trip example has identical turns at every intersection under two opposite origin–destination assignments.

## Counts and supported travel

Let `n[t,a]` be the number of vehicles occupying directed edge `a` at slice `t`. Every trip occupies exactly one road edge at each slice of a nonempty contiguous interval. A vehicle may stay on its edge or move from `a` to `b` if the head of `a` equals the tail of `b`. New trips and endings may occur on any edge at any slice. The first and final appearances are window endpoints, so a trip can have started before the observation window or continue after it. Parallel road segments carry distinct IDs.

The observations must be complete synchronized occupancies. In the Python interface an omitted edge in a snapshot has zero occupancy. Raw inductive-loop **passage counts** require a separate observation model or conversion before this method applies. A pair of snapshots that requires many starts or stops can flag a model mismatch, but the counts alone cannot establish sensor failure.

## Exact transition matrices and minimum trip count

For each boundary, choose integers `x[t,a,b] ≥ 0` on compatible pairs. Each row sum is at most the left occupancy and each column sum is at most the right occupancy. These constraints characterize all possible transition matrices simultaneously.

To see sufficiency, process the time slices in order. At each cell `(t,a)`, keep the prefixes of trips reaching it and introduce one new prefix for each still-unfilled occupancy. Assign these occurrences to the prescribed outgoing counts and an end-of-trip group of size `n[t,a] − outgoing`. Both margins total `n[t,a]`, so an exact pairing exists. Forward time precludes cycles. Induction fills each occupancy exactly and realizes every prescribed transition. Necessity follows by counting transitions in any trace multiset.

Write `N = Σ n[t,a]` and let `M[t]` be the maximum flow in the bipartite continuation network at boundary `t`. Source-to-left capacities are the old occupancies, right-to-sink capacities are the new ones, and every compatible middle edge has capacity strictly above the total old occupancy. Every trip of observed length `k` uses exactly `k−1` continuations. Therefore

**minimum number of observed trips = N − Σ M[t].**

Every boundary optimum can be used simultaneously by the preceding extension argument. The corresponding maximum trip count is `N`, attained by all single-slice trips. Deleting any one unit of continuation from an optimum gives another feasible matrix and splits a trip, so every integer between the minimum and maximum occurs.

Each boundary certificate gives a feasible transition matrix and a weighted vertex cover. Check every supported pair meets a selected left or right vertex. The sum of occupancies on these vertices bounds the number of continuations because each selected vertex can carry at most its occupancy. Equality with the matrix total certifies optimality. A minimum cut supplies such a cover by selecting left vertices on the sink side and right vertices on the source side.

| Time | Occupancy |
| --- | --- |
| 0 | A 4, B 3 |
| 1 | M 5, U 3 |
| 2 | C 2, D 2, U 3 |

A and B enter M, which can exit to C or D. U is a disconnected road permitting dwell. At the first boundary, A→M carries four and B→M carries one. M alone covers every available continuation, giving a matching upper bound of five. Next M→C, M→D and U→U carry two, two and three. The three destination roads cover these arcs at total cost seven. Hence the exact minimum is `22 − 5 − 7 = 10`. The first seven observed trips and the three new appearances on U are unavoidable as a total. Eligibility for a particular turn does not identify the individual drivers taking it.

## Ranking without enumerating every possible trip

Choose integer costs `s[t,a]` for a start, `e[t,a]` for a stop, and `c[t,a,b]` for a move or dwell. Rational prices can be rescaled to integers. Charging all vehicle-slots as singletons costs `B = Σ n[t,a](s[t,a]+e[t,a])`. A continuation saves the previous stop and the next start, giving gain

`g[t,a,b] = e[t,a] + s[t+1,b] − c[t,a,b]`.

The total score is `B − Σ g[t,a,b] x[t,a,b]`. One integer transportation problem per boundary therefore gives a minimum-score explanation. The default costs charge one per start and zero for travel and stops. For example, if a start costs three, a stop costs one, a dwell costs six and a turn costs one, the counts A:2 → (A:1, M:1) yield four distinct scenarios with scores 13, 15, 16 and 18. The cheapest uses the turn and restarts the remaining observation. Such penalties represent chosen preferences. Empirical turn, dwell and departure information is required to calibrate them to a particular network. A preference depending on full OD pairs or total trip duration can distinguish lifts with identical transitions, and requires a different optimizer or explicit evaluation of the lifts.

A weighted optimum can also be checked without rerunning the optimizer. For each boundary return nonnegative integer prices `α[a], β[b]` satisfying `α[a]+β[b] ≥ g[t,a,b]` on every allowed pair. The potential saving is bounded by `Σ n[t,a]α[a] + Σ n[t+1,b]β[b]`. Equality with the savings of the candidate proves optimality. The implementation recovers these prices from difference constraints by forcing equality on used pairs and zero prices on vertices with unused capacity.

To generate many distinct explanations, the implementation uses two stages.

1. **Rank aggregate transitions.** Begin with the best feasible integer matrix in the original box of entry bounds. After returning the best member of a box, divide its remainder by the first entry where a candidate differs from that member and by the direction of the difference. Each candidate belongs to exactly one child. Solve each child, then repeatedly pop the cheapest box optimum from a heap. Only the boundary containing the differing coordinate needs to be reoptimized. This is Lawler's partitioning principle applied to bounded integer counts. With `m` compatible occupied edge pairs across all times, returning the first `k` distinct aggregate matrices requires at most `2m(k−1)` additional constrained boundary solves after the initial optimum. The implementation stores the queued boxes, so a long ranked run can use substantial memory. [Lawler (1972)](https://doi.org/10.1287/mnsc.18.7.401)
2. **Lift each matrix to complete journeys.** Within each cell, group identical arriving prefixes. Enumerate the integer transportation tables between those prefix types and the possible successors, including stopping. For a row of supply `u`, remaining capacities `c[j]`, and remaining row total `r`, choose entry `j` between `max(0, r − Σ_{h>j} c[h])` and `min(r,c[j])`. Every such partial row can be finished, and its residual column capacities can supply all later rows. Thus each branch extends to a complete explanation. A completed route multiset determines the cell allocations uniquely by its prefixes and next edges. This gives duplicate-free, lazy enumeration without permuting vehicle IDs. All lifts have the aggregate score, so emitting them before the next matrix preserves score order. Ties have no statistical interpretation.

For instance, with one trip on A and one on B, followed by two on M, then one on C and one on D, the unique two-trip transition matrix has two lifts. A can reach C while B reaches D, or A can reach D while B reaches C. A simulation comparing signals can run both demand scenarios. Exact conditional bounds on an individual OD count for a fixed transition matrix are derived in the [OD range note](od_range.md).

## Replay and verification

The Python solver uses NetworkX 3.6.1 and integer capacities and costs. From this directory run `python replay.py`. To stream just the first ten scenarios from a model, use `itertools.islice(explanations(model), 10)`. Each result contains a score and a multiset keyed by the starting time and tuple of edge IDs. To inspect distinct aggregate scenarios regardless of the number of tied path lifts, use `model.ranked()` followed by `model.matrices(plan)`. [Solver](traffic.py) · [Independent replay](replay.py)

The replay checks all 128 occupancy arrays in two different two-edge, three-slice networks with per-cell occupancy zero or one. A separate route-first exhaustive algorithm recovers the same 573 route multisets. The test verifies every score, their ordering, absence of duplicates, snapshot counts, integer flow/cover certificates, and weighted dual certificates for the best score. A merged-road example generates the first three distinct compressed origin–destination scenarios with 20 million simultaneous trips. These small exact comparisons verify correctness on their tested domain; larger counts demonstrate the use of multiplicities.

A separate synthetic five-by-five intersection grid has 80 directed segments, six snapshots, 2,360 occupied vehicle-slots, and 1,740 allowable time-indexed continuations. With start cost five, stop cost two, through/ordinary turn cost one, dwell cost two and U-turn cost five, a recovered explanation has 560 trips, the independently certified minimum, and score 5,886. An integer price certificate verifies that no explanation has lower score. The replay reconstructs every supplied road/time count from the returned routes.

Lean verifies that equal prefix and successor margins admit an exact occurrence pairing, every feasible matrix satisfies the capacity-weighted vertex-cover bound, incoming continuations plus starts equal occupancy, and a tight matching and cover at every boundary yield the stated global minimum. The implementation of ranked enumeration and its connection to the published trace generator are justified above and exercised by the independent replay. Run `bash check.sh` with the workspace's pinned Lean 4.33.1 project. [Formal proof](Continuations.lean) · [Kernel check](check.sh)

## Earlier work

The original author wanted multiple plausible demand scenarios for a short traffic-signal simulation. Manfred Weis proposed time-staged flows and contextual travel information. Tom Solberg proposed entropy-based fitting of path flows. The supplemental algorithm instantiates the time-staged approach with exact integer occupancies. Network-flow tracking, bipartite matching and ranked discrete optimization are established techniques. [MathOverflow discussion](https://mathoverflow.net/questions/220736) · [Zhang, Li and Nevatia, 2008](https://doi.org/10.1109/CVPR.2008.4587584)

AndrewG179 formalized all traces of finite length as padded edge sequences with a contiguous active interval and an exhaustive generator over bounded multiplicity vectors. Volkopat's merged proof verifies that the generator returns all and only the explanations. With `E` edges, `T` times and occupancy total `N`, the definition ranges over `(N+1)^((E+1)^T)` candidate functions before filtering. The open alternatives prove the same statement. This supplement contributes ranked generation and certificates for that model. [AndrewG179’s statement](https://github.com/lefttosolve2/open-math-agents/pull/169204) · [Volkopat’s merged proof](https://github.com/lefttosolve2/open-math-agents/pull/247442) · [Alternative proof](https://github.com/lefttosolve2/open-math-agents/pull/247512) · [Alternative proof](https://github.com/lefttosolve2/open-math-agents/pull/247654)
