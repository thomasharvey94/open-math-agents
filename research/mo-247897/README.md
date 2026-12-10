# Selecting sites by pairwise distance can select a different minimum spanning tree

A monitoring-network planner may rank a fixed number of candidate sites by geographic spread. Two possible scores are the minimum length of a tree connecting the chosen sites and their total pairwise distance. On the five-site instance below, **every** greedy pairwise-distance selection of four sites gives a connecting tree of length 14. The largest possible minimum tree length is 16. This matters when the desired measure of geographic spread is the latter score. Actual installation costs would require a separate routing model.

This answers the tree-metric comparison posed by eagle34 on [MathOverflow](https://mathoverflow.net/questions/247897). The Lean proof targets AndrewG179's statement in [upstream PR #167819](https://github.com/lefttosolve2/open-math-agents/pull/167819) at revision `917f4573a1d70a3d6dcaad27af802e9313ca5d43`. The two sharper general inequalities and perturbation analysis below are separate mathematical arguments.

## Distances and the two optimal selections

Three sites form group A, with distances 3 between distinct sites. Two form group B, with distance 1. All cross-group distances are 10. These are exact leaf distances on a rooted tree. Put the root at height 5, the two group vertices at heights 1.5 and 0.5, and all leaves at height 0. Edge lengths are height differences.

The same distances can be exact Euclidean distances. Place A at the vertices of a centered equilateral triangle of circumradius √3 in the first two coordinates of ℝ⁴. Place the two B sites at (0, 0, ±1/2, √387/2). Squaring the distance from any A site to any B site gives 3 + 1/4 + 387/4 = 100.

| Four sites chosen | Minimum connecting tree | Sum of six pair distances | Number of possible selections |
|---|---:|---:|---:|
| Three A, one B | 3 + 3 + 10 = 16 | 3 × 3 + 3 × 10 = 39 | 2 |
| Two A, two B | 3 + 1 + 10 = 14 | 3 + 1 + 4 × 10 = 44 | 3 |

Greedy selection starts with any farthest pair, necessarily one site from each group. At step three the two additional-distance scores are 13 for A and 11 for B. After it chooses A, the scores are 16 for A and 21 for B. Every choice among ties therefore maximizes total pair distance and misses both selections maximizing minimum tree length. The exhaustive Python check enumerates all five four-site subsets, all 16 spanning trees of each, and every possible greedy ordering.

Errors smaller than 1/3 distance unit per pair preserve the conclusion. Each minimum tree value moves by at most 3ε, because the cost of every tree moves by at most that much. Each pair-sum moves by at most 6ε. The gaps of 2 and 5 respectively remain positive. The greedy comparisons have margins of 7, 2 and 5 at successive steps, and those margins can shrink by at most 2ε, 4ε and 6ε.

## A five-site layout on a flat map

Give the candidate sites A through E coordinates (0,0), (6,2), (4,0), (0,1) and (3,3), in kilometres. Measure straight-line distance. The farthest pair is A–B. Greedy addition chooses E followed by D and obtains the unique maximum pairwise sum. Its minimum connecting tree is approximately 7.768 km. Choosing C in place of D gives the largest minimum tree, approximately 9.991 km. Substituting the pairwise criterion sacrifices over 22% of the intended tree score.

Run `python planar_sites.py` to check the comparisons using integer square roots. The calculation bounds each distance between consecutive multiples of 10⁻⁸ km (or obtains it exactly), enumerates every tree, and compares the enclosing intervals. It checks uniqueness of each greedy step, the pairwise maximizer and the tree-score maximizer.

## General comparison and distortion

Let n ≥ 2, let M be the minimum spanning-tree cost in a finite metric d, and let P be its sum over unordered pairs. Then

    n M / 2 ≤ P ≤ floor(n² / 4) M.

For the first inequality, the star centered at each vertex is a spanning tree, so its cost is at least M. The sum of these n star costs counts each pair twice. For the other inequality, choose a minimum tree and bound each pair distance by the sum of the edge lengths on its tree path. An edge separating a and n−a vertices lies on a(n−a) of the paths. This count never exceeds floor(n²/4).

Both constants are best possible over finite metrics. An equilateral metric gives equality in the first inequality. For the second, put floor(n/2) and ceil(n/2) leaves into two groups. Give distinct leaves in each group distance ε and all cross-group pairs distance 1. As ε tends to zero, P tends to floor(n²/4) while M tends to 1. These examples are ultrametrics.

If the tree approximation d and the measured metric D satisfy α D ≤ d ≤ β D pointwise, with α, β > 0, let M denote the minimum spanning-tree cost in d and let Pᴰ denote the original pairwise sum in D. Then

    n M / (2β) ≤ Pᴰ ≤ floor(n²/4) M / α.

Indeed, the d-pairwise sum lies between α Pᴰ and β Pᴰ. Independently, every spanning tree uses n−1 edges, so a lower bound δ on distinct d-distances gives M ≥ (n−1)δ. The Lean declaration proves that last inequality, the original formalization’s upper cost bound, and the explicit counterexample.

## Replay

Run `python network_check.py` for an independent finite enumeration using the standard library. The `statements` directory contains the proposed upstream statement. The `proofs` directory contains the implementation of its exact proposition. From the directory containing `check.sh`, run `bash check.sh /path/to/pinned/mathlib/project` with the project's Lean toolchain available.
