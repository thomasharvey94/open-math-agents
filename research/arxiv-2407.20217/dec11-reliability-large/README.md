# The eleven-terminal, sixteen-link Petersen subdivision

For eleven terminals and sixteen identical independent links, **subdivide any one Petersen edge**. This topology uniquely maximizes the probability that all terminals remain connected, up to relabeling, for every link survival probability $0<p<1$. At $p=0.9$ the probability is 0.9767640719622132. The enumeration permits loops and parallel links through the reduction below. It addresses the $q=1,r=+1$ instance of Landgren and Steif’s conjectured $m=15q+r$ family. The calculations here are finite. [Landgren and Steif, Conjecture 2](https://arxiv.org/html/2407.20217#S10.SS2)

| Terminals / links | Optimal design | Biconnected multigraph classes | Counts for increasing surviving size $n-1,\dots,m$ |
|---|---|---:|---|
| 9 / 14 | Contract one Petersen edge | 64,179 | 1,200, 1,448, 902, 356, 91, 14, 1 |
| 10 / 15 | Petersen | 203,313 | 2,000, 2,172, 1,230, 445, 105, 15, 1 |
| 11 / 16 | Subdivide one Petersen edge | 591,903 | 2,800, 2,896, 1,558, 534, 119, 16, 1 |

The nine-terminal case was separately checked by direct enumeration of all 194,909 connected loopless multigraphs of minimum degree at least two. The ten-terminal row reproduces the known Petersen optimum and extends the computational comparison to multigraph competitors. Rela, Robledo and Romero proved the simple-graph optimum in 2017. [Rela, Robledo and Romero](https://doi.org/10.1007/978-3-319-72926-8_35)

For each row every candidate had a weakly smaller coefficient at each size, and only one isomorphism class attained the full vector. Multiplication by the strictly positive weight $p^s(1-p)^{m-s}$ at each size $s$ proves uniqueness throughout the interior. All connected graphs tie at either endpoint. At eleven vertices, the 591,903 classes represent 20,411,823,732,300 vertex-labeled multigraphs. There are 4,989,600 labelings of the winner. For ten vertices these numbers are 637,031,984,400 and 30,240.

## Why biconnected simple supports suffice

A loop cannot be present in an optimal graph. Replacing the loop by a copy of a spanning-tree edge $e$ never hurts connectivity. When the replacement and the tree minus $e$ survive and all other old edges fail, connectivity strictly improves. This event has positive probability.

A bridge is also strictly improvable here. Contract it to obtain $H$. The old reliability equals $pR_H$. Because the original loopless graph has positive excess, $H$ contains a nonbridge edge $f$. Subdivide $f$ with the vacated vertex. Conditioning on the two new links and comparing with deletion–contraction for $H$ gives a gain of $p(1-p)R_{H-f}>0$.

Finally suppose the loopless graph has no bridges but has a cutvertex $v$. Divide its edges between two connected subgraphs $A,B$ sharing only $v$, each containing another vertex. Choose an edge $uv$ in $A$ and a vertex $w\ne v$ in $B$. Rewire that edge as $uw$. In every previously connected state $B$ already connects $w$ and $v$. Thus the rewiring preserves connectivity. To obtain strict improvement, let all edges of $A$ survive and let the surviving edges in $B$ consist of a spanning tree minus one edge along its $v$–$w$ path. Since $uv$ is not a bridge and $A$ attaches to the rest only at $v$, $A-uv$ stays connected. The new edge joins the two components of $B$ through $A$ whereas the original cannot. This positive-probability event establishes strict improvement for every interior $p$.

## Reproduce the exhaustive check

Use a C++20 compiler, Python 3 and nauty 2.9.3. If nauty is already built, set `NAUTY_BIN` to the directory containing `geng` and `multig`, and run `bash replay.sh 11`. Substitute `9` or `10` to reproduce the calibration rows. There is no graph file to download. If using the official source tarball, `NAUTY_ARCHIVE=/path/to/nauty2_9_3.tar.gz bash build_nauty.sh` checks its SHA-256 and builds the two needed tools locally. The graph stream has bounded memory. [Runner](replay.sh) · [Official nauty distribution](https://pallini.di.uniroma1.it/) · [McKay and Piperno, Practical Graph Isomorphism II](https://doi.org/10.1016/j.jsc.2013.09.003)

At order $n$, `geng -C n n:m` enumerates biconnected simple supports. For any such support its number of edges lies between $n$ and $m$. Then `multig -G -em` assigns positive multiplicities summing to $m$ and discards isomorphic assignments. The reference program creates the exact nine-, ten-, or eleven-vertex Petersen topology separately. The checker derives its target counts by enumerating all physical edge survival states. Vertex-labeled totals are computed by summing $n!/|\operatorname{Aut}(G)|$. All totals fit in signed 64-bit arithmetic since even $591903\cdot11!<2.4\cdot10^{13}$. [Reference graphs](reference.py) · [Counting implementation](check.cpp)

Every coefficient for every enumerated graph is recomputed two ways.

1. Form a spanning tree. Its six fundamental cycles give a six-dimensional binary cycle-space representation, with one column per physical link. A removed edge set preserves connectivity if and only if its columns are independent. A dependence is a nonzero cut-space vector supported in the removed set, exactly a cut contained in that set. The checker enumerates independent column subsets up to size six. At depth five it counts possible independent final columns by masking those in the existing span.
2. Enumerate all nontrivial cuts by visiting vertex subsets that omit a fixed vertex in Gray-code order. A set of up to five failed links disconnects the graph exactly when it contains one of these cuts. For each cut, mark its supersets of size at most five and count each marked state once. For six failed links, connectivity means the surviving edges form a spanning tree, so the checker independently takes a Laplacian cofactor determinant by fraction-free integer elimination. The cofactor is positive definite. Its principal minors count rooted forests with fixed roots and are at most $2^{16}$. Its mixed minors are bounded by Cauchy–Schwarz on the corresponding exterior power, so the products in the elimination also fit in signed 64-bit integers.

Both methods must agree before the graph contributes to the result. The reference, every matching graph and a deterministic sample also pass direct edge-state union–find. Identical link reliability is essential to the coefficient comparison. An installation with shared failure modes, heterogeneous link reliabilities or fixed routing constraints requires a model incorporating those conditions.
