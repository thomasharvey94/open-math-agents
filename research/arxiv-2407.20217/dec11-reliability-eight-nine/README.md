# Eight and nine terminals with five excess links

For eight terminals and thirteen links, contract the Petersen edges $(0,1)$ and $(3,8)$ in the labeling below. For nine terminals and fourteen links, contract any single Petersen edge. **Each resulting graph is uniquely optimal up to isomorphism for every survival probability $0<p<1$.** The nine-terminal result verifies the first $m=15q-1$ case of Landgren and Steif’s Conjecture 2. Vertices remain operational, every physical link survives independently with the same probability, and all terminals must stay connected. [Source and model](https://arxiv.org/html/2407.20217#S10.SS2)

| Terminals / links | Counts of connected edge subsets from size $n-1$ to $m$ | Classes with minimum degree two or greater, connected | Distinct profiles among them | Connectivity at $p=0.9$ |
|---|---|---:|---:|---:|
| 8 / 13 | 720, 948, 648, 280, 78, 13, 1 | 52,727 | 8,549 | 0.9932772590424 |
| 9 / 14 | 1,200, 1,448, 902, 356, 91, 14, 1 | 194,909 | 25,945 | 0.99093379555116 |

Multiply the size-$s$ count by $p^s(1-p)^{m-s}$ and sum to obtain the connectivity probability. For each size pair the displayed profile weakly dominates every other profile examined, with strict advantage in at least one coordinate. Exactly one graph class realizes it. For the Petersen graph labeling, use outer pentagon vertices $0,\ldots,4$, inner pentagram vertices $5,\ldots,9$, and spokes $(i,5+i)$, with inner star steps of two modulo five. The replay constructs and checks the contractions against the winning multiplicity matrices.

## Why the search can omit loops and degree-one vertices

Replace any loop by a parallel copy of an edge $e$ from a fixed spanning tree. This preserves connectivity for every coupled state and strictly improves it when the replacement and the tree minus $e$ survive while all other original links fail. Such states have positive probability for every interior $p$.

Next consider a connected loopless graph with a bridge. Contract that bridge to obtain $H$, so the original reliability was $pR_H$. Since the excess is positive, $H$ has a non-bridge edge $f$. Subdivide $f$ with the available vertex, using two links in series, to obtain $G'$. Conditioning on the new links gives $R_{G'}=p^2R_{H/f}+2p(1-p)R_{H-f}$. Deletion–contraction for $H$ now gives $R_{G'}-pR_H=p(1-p)R_{H-f}>0$. In particular every connected degree-one graph is strictly improvable. The verification includes all loopless minimum-degree-two graphs and permits parallel links.

## Reproduction and coverage

Run `bash replay.sh 8` and `bash replay.sh 9` with Python 3.10 or later and g++ supporting C++20 and unsigned 128-bit integers. Each command uses one computational worker, compiles to temporary storage, and prints the report. [Runner](replay.sh) · [Graph enumeration and independent checks](verify.py) · [Coefficient counter](coefficients.cpp)

The enumeration adds a vertex of maximal degree to a smaller multigraph, considering each incident multiplicity compatible with that choice. Every target has a maximal-degree vertex and hence a generated parent. Minimum degree two is imposed only on the final graph. If a graph on $k$ vertices has $e$ edges, the parent has at most $e-\lceil2e/k\rceil$ edges. This monotone bound limits the size of intermediate enumerations. Canonicalization sorts vertices first by incident multiplicity multisets and then refines each group by multisets of weights to the other groups. All permutations still tied after refinement are considered.

For the two sizes there are respectively 58,787 and 222,507 isomorphism classes of eligible graphs including disconnected ones. Labeled counts obtained from orbit–stabilizer are 1,715,458,752 and 56,570,292,720. Python independently verifies these totals by inclusion–exclusion on the vertices whose degree is at most one. For a prescribed set of deficient vertices, its internal edges are a matching, and each remaining deficient vertex has at most one link to the other vertices. Unrestricted multiplicities among the latter are counted by stars and bars.

For each graph the counter computes the connected polynomial on each induced vertex subset $S$, graded by failed edges. From $(1+x)^{e(S)}$ subtract $x^{\lvert\delta(T,S\setminus T)\rvert} F(T)(1+x)^{e(S\setminus T)}$ for every proper $T\subset S$ containing a distinguished vertex. These are exactly the states whose component at the distinguished vertex is $T$. Only failure counts zero through six can contribute to a connected spanning subgraph. Evaluation at $x=4096$, retaining the low 84 bits, recovers the seven exact coefficients since $\binom{14}7=3432<4096$. Each graph’s spanning-tree coefficient is also checked against the integer determinant of its Laplacian cofactor. A deterministic sample and every maximal-profile representative are checked by enumerating individual physical edge subsets.

The SHA-256 digests of sorted compact JSON rows consisting of seven surviving-edge counts followed by their class multiplicity are `f5dd476884960fb6f2a8d573709b436321e7fa584e255e2042bafcc3d265834d` (eight) and `c157b1d173c17ea5715c9fd656afe93eac2e3dcd5c79a024e3923fa3b7c29f62` (nine). The full conjecture extends over infinitely many sizes.
