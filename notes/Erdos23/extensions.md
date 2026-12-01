# How much can two new vertices change a near-balanced pentagon blowup?

For a triangle-free graph $G$, let $b(G)$ be the minimum number of edges whose removal makes $G$ bipartite. Equivalently, it is the minimum number of monochromatic edges in a two-coloring. The following results concern the six explicit cores on 23 vertices in Brendan McKay's extremal catalogue and a family containing those cores. [Catalogue](https://users.cecs.anu.edu.au/~bdm/data/minbip.tar) · [Left to Solve target](https://lefttosolve.com/p/Erdos23.erdos_23.variants.n5.R2.H2.R2.H1)

**One vertex.** Every triangle-free one-vertex extension of any of the six cores has $b=20$.

**Two vertices.** Every triangle-free two-vertex extension has $b\le25$. Exactly one unlabelled extension attains 25: the complete blowup of a pentagon with five vertices in every cell. Every other extension has a two-coloring with at most 24 monochromatic edges. The Lean file proves both assertions for the explicit cores using only Mathlib. Identifying every possible 23-vertex extremal graph with a catalogue entry is a separate enumeration. [Standalone Lean proof](PentagonExtensions.lean) · [Independent Python enumeration](extension_check.py)

## A family in every size

Let $k\ge3$. Take five independent cells $A,B,C,D,E$ in cyclic order of sizes $k,k+1,k,k+1,k+1$. Join consecutive cells completely and remove a matching of any size $m\le k+1$ between $D,E$. Number the cells internally so the matching consists of diagonal pairs. The core has $b=k(k+1)$. Leaving only $A$–$B$ monochromatic gives the upper bound. For the lower bound, use the $k(k+1)$ edge-disjoint pentagons
$$
 A_i B_j C_i D_j E_{i+j+1\bmod(k+1)} A_i,\qquad 0\le i<k,\ 0\le j\le k .
$$
No pentagon uses a deleted pair.

A new vertex has an independent neighborhood. If it meets no two consecutive cells, its neighborhood lies in the two neighbor cells of one pentagon vertex. Otherwise it uses both endpoints of a removed $D$–$E$ pair. Those endpoints exclude every other vertex of $D,E$ and all of $A,C$, so its remaining neighbors lie in $B$. In the first case, choose the sole monochromatic interface outside the two-edge path joining the neighbor cells and different from $D$–$E$. This costs $k(k+1)$ and makes the neighbor cells the same color. In the second case leave $C$–$D$ monochromatic and flip the matched endpoint in $D$. This removes $k$ monochromatic edges and adds $k$. All neighbors of the new vertex now have one color. Giving it the opposite color proves the one-vertex result.

If a two-vertex extension costs at least $(k+1)^2$, each new vertex must have degree at least $2k+2$: delete it, use the one-vertex result, and choose its cheaper color. Both core neighborhoods then have size at least $2k+1$. The exceptional matched-pair neighborhood has size at most $k+3$. Each remaining neighborhood is of an ordinary pentagon type and omits at most one of its permitted vertices. If the two new vertices are adjacent, their types must be adjacent. Incompatible types share an allowed cell of size at least $k>2$, while the neighborhoods of adjacent vertices must be disjoint.

Consequently the graph is a subgraph of a pentagon blowup on $5(k+1)$ vertices. If its cell sizes are $n_i$, a two-coloring can leave only the smallest interface monochromatic. Its size is bounded by $(\prod_i n_i)^{2/5}\le(k+1)^2$, with strict inequality unless every cell has size $k+1$. In the balanced case a single absent edge permits choosing its incomplete interface, again giving strict inequality. The complete balanced graph attains $(k+1)^2$ by the analogous edge-disjoint pentagons with all $k+1$ choices for both indices. The general argument is written here; the standalone Lean theorem verifies $k=4$.

There is a quantitative gap when the two new vertices cannot be assigned pentagon types extending the fixed original cells. An exceptional neighborhood gives a vertex of degree at most $k+4$. For ordinary types the only obstruction is an edge between two incompatible types. Their disjoint core neighborhoods then fit into at most three cells, so one vertex has degree at most $\lfloor3(k+1)/2\rfloor+1$. Deleting that vertex and using its cheaper color gives
$$b(G)\le k(k+1)+\lfloor(3k+5)/4\rfloor.$$

