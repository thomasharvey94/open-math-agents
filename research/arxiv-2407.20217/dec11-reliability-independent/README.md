# Independent check of the six-vertex, eleven-link reliability envelope

Let every physical link survive independently with the same probability $0<p<1$. The objective is that **all six vertices stay connected**. Parallel links are separate physical links. Landgren and Steif allow loops, identify the unique large-$p$ winner in Proposition 10.5, and exhibit a competing graph with more spanning trees. Their Conjecture 2 concerns all graphs with $m=n+5$. The calculation below classifies only $(n,m)=(6,11)$, including intermediate $p$. [Landgren and Steif, sections 2.2 and 10.2](https://arxiv.org/html/2407.20217)

| Design | Small-$p$ candidate | Large-$p$ candidate |
|---|---|---|
| Construct from $K_6$ by removing | Two vertex-disjoint 3-vertex paths | A 4-vertex path and a disjoint edge |
| Counts of connected spanning subsets with 5 through 11 links | (225, 368, 309, 163, 55, 11, 1) | (224, 370, 310, 163, 55, 11, 1) |
| Number of distinct labelings | 90 | 180 |

For $p<1-1/\sqrt2$ the first graph alone is optimal up to isomorphism. For $p>1-1/\sqrt2$ the second graph alone is optimal. At $p=1-1/\sqrt2$ exactly these two tie. Writing $q=1-p$, their reliability difference in table order is $p^5q^4(1-4p+2p^2)$. The benchmark assumes equally reliable links and independent failures. Shared routes, spatially correlated outages and inhomogeneous link reliabilities require a separate model.

## Reproduce the finite classification

Run `python verify.py` from this directory. The Python standard library suffices. The program constructs every multigraph by adding a vertex to a smaller loopless multigraph. It considers every admissible vector of incident multiplicities up to the eleven-link budget. Some parents are disconnected. Rejecting an augmentation whose added vertex does not have maximal degree preserves completeness because every graph has a maximal-degree vertex which can be removed to recover a parent. At each size the program identifies isomorphic graphs by sorting vertices by their full incident multiplicity multisets and considering every ordering within each group. The number of canonical minimizers gives the automorphism count. [Independent verifier](verify.py)

This yielded 7,895 isomorphism classes, of which 5,746 are connected. Their labeled counts, checked by summing $6!/|\mathrm{Aut}(G)|$, are 4,457,400 and 3,385,140. A second count for labeled connected graphs subtracts each possible proper component of vertex zero, times an arbitrary graph on the remaining vertices. Labeled parallel edges are not individually permuted in these totals. Individual edge copies are counted separately in the reliability calculation.

For a partition $P$ of the six vertices, let $h(P)$ count edge copies internal to its blocks. The number of size-$s$ edge subsets staying inside the partition is $\binom{h(P)}s$. A spanning subset with component partition $Q$ is counted whenever $Q$ refines $P$. Möbius inversion isolates connected subsets, giving

$$C_s=\sum_P (-1)^{|P|-1}(|P|-1)!\binom{h(P)}s.$$

The replay enumerates the 203 set partitions as restricted-growth strings. It obtains 927 different coefficient vectors. Only the two rows above are maximal in componentwise order, each with a single graph class. Every other vector is strictly dominated in at least one coordinate and weakly dominated in all the rest by a maximal vector. The weights $p^s q^{11-s}$ are positive throughout the interior, ruling out any other tie.

The SHA-256 of the sorted compact JSON array of rows `[C5,C6,C7,C8,C9,C10,C11,unlabelledCount]` is `5f867fee5adb4493ba75100d5144bf207e6a923b2ca25df59377573502077039`. This matches the independent enumeration that tests physical edge subsets individually. The same digest with vertex-labeled counts is `1d10673d5ba372778629de916225620d4bd621d90c91195596013e5e0026ac9a`. To export both arrays use `python verify.py --histograms histograms.json`.

## Loops and Petersen witnesses

A loop makes no connectivity contribution. Replace it by a copy of an ordinary edge $e$ from a chosen spanning tree. Under the coupling that gives the replacement the old loop's survival, connectivity increases strictly in probability. The event that every tree edge except $e$ survives, all other old links fail, and the replacement survives has positive probability. On this event only the replacement graph connects all vertices. Hence a graph with a loop cannot maximize reliability for an interior $p$.

For an independent check of membership in the conjectured family, index the outer Petersen pentagon by $0,\ldots,4$, connect $i$ to $5+i$, and join each inner vertex $5+i$ to $5+((i+2)\bmod 5)$. Contracting $(0,1),(2,3),(4,9),(5,7)$ produces the first winner. Replacing the last contraction by $(8,5)$ produces the second. Both have chains of lengths zero and one, so are balanced weak Petersen subdivisions. The verifier enumerates contractions and compares their multiplicities with the canonical winning graphs.
