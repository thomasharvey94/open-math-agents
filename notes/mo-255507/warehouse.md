# An exact warehouse rearrangement algorithm and its complexity

[Karu's warehouse problem](https://mathoverflow.net/questions/255507) asks for an order of moves, with temporary storage, shelf capacities, and a cost combining the number of moves with the distance the mover travels. Matching articles to shelves is already done in the input. Under the common one-article-at-a-time model, an exact shortest-path algorithm handles the stated constraints. Finding an optimum is NP-hard even with unit articles, private shelves, no capacity conflicts and planar Manhattan distance.

## Modeling the moves

Article \(i\) has size \(s_i\ge0\), original shelf \(C_i\), destination \(D_i\) and permitted temporary shelf \(S_i\). Each shelf has a capacity. The mover picks up one article, walks to a different allowed shelf, deposits it, and may then walk empty to the next pickup. Empty and loaded travel both count. A move costs \(\alpha+\beta(d_{\rm empty}+d_{\rm loaded})\), where \(\alpha,\beta\ge0\). Distances are shortest-walk distances between shelves. A starting location, finishing location or both can be supplied. In the hardness construction both endpoints are free. The original question leaves the starting location, carrying capacity and walk geometry unspecified, so these conventions matter when applying the result.

## Exact algorithm

A state consists of all current article shelves \(\ell=(\ell_1,\ldots,\ell_n)\) and the position \(p\) of the unladen mover. From each state, consider each article \(i\) and each distinct \(q\in\{C_i,S_i,D_i\}\setminus\{\ell_i\}\). If the used space on \(q\) plus \(s_i\) fits, add an edge with new state \((\ell[i\mapsto q],q)\) and weight

$$
\alpha+\beta\bigl(d(p,\ell_i)+d(\ell_i,q)\bigr).
$$

For a free start use a special initial position with zero first empty-walk distance. Join finished layouts to a terminal state with the appropriate final empty-walk cost. Run Dijkstra and recover moves through predecessor pointers. Return infeasible if the terminal is unreachable. [Dijkstra's original paper](https://doi.org/10.1007/BF01386390) proves the nonnegative shortest-path algorithm.

Each feasible move is an edge, and an edge reconstructs its feasible move. Between pickups and drops, replacing travel by a shortest walk can only decrease the objective. Thus a minimum-weight path gives exactly an optimal schedule. The full layout distinguishes capacity states that the set of delivered articles alone cannot identify. Repeated use of a temporary shelf, returns to an original shelf and moving a delivered item again are all allowed by these transitions. If a variant forbids some of these moves, remove the corresponding edges or record the required history.

If there are \(b\) relevant shelves, there are at most \(V=(b+1)3^n+1\) states and \(2nV+V\) edges. A binary-heap shortest-path search uses \(O((V+E)\log V)\) heap and edge operations. The accompanying Python implementation generates edges on demand and stores complete layout tuples. Copying and hashing an \(n\)-entry tuple costs \(O(n)\); constructing one state's occupancy array costs \(O(n+b)\). Rational distances and weights can be passed as exact fractions. The function returns an optimal route or identifies infeasibility.

## Hardness with usable temporary storage

Let \(V\subset\mathbb Z^2\), \(n=|V|\ge1\), define an induced grid graph by joining points at Manhattan distance \(1\), and put \(K=4n\). For each grid vertex \(v\), place its original, destination and temporary shelves at

$$
C_v=Kv,\qquad D_v=Kv+(1,0),\qquad S_v=Kv+(2,0).
$$

All shelves are distinct. Give every item size one and every shelf capacity one. All shelf coordinates are integers of bit length \(O(\log n+\max_v\mathrm{bits}(v))\). Use \(\alpha=\beta=1\). There is a successful schedule with **cost strictly below \(Kn+n\)** if and only if the grid graph has a Hamiltonian path.

* **Yes.** Follow a Hamiltonian order, delivering each item directly. The \(n\) loaded journeys cost \(n\) in distance. Each empty journey to the next original shelf costs at most \(K+1\). Thus total distance is at most \(K(n-1)+2n-1<Kn\), and there are \(n\) moves.
* **No.** Any successful route must pick up every article from its original shelf at least once. Read the original shelves in their order of first visit. The traveled distance is at least the length of this visiting order by the triangle inequality, regardless of what the mover did between visits. Each distinct consecutive pair has distance at least \(K\), and without a Hamiltonian path at least one pair has distance at least \(2K\). The route therefore travels at least \(Kn\) and performs at least \(n\) moves. Temporary moves, including returns from a destination to a temporary shelf, cannot give a cheaper route.

[Itai, Papadimitriou and Szwarcfiter](https://doi.org/10.1137/0211056) prove NP-completeness of Hamiltonian path for finite grid graphs, including unspecified endpoints in Corollary 1. This gives the claimed polynomial reduction without requiring an arbitrary distance matrix. The direct-transfer routing restriction is related to the classical [stacker-crane problem of Frederickson, Hecht and Kim](https://doi.org/10.1137/0207017). Their approximation ratio concerns the classical routing model; the capacity and staging rules above require their own analysis.

The official Lean pair checks the grid-path equivalence for arbitrary valid move lists. The standalone finite search checks the capacity and stage transitions, erases cycles in the complete mover-and-layout state, and proves that its computed set of costs answers every budget query exactly for nonnegative integer fees. In the executable audit, the shortest-path solver matched an independent exhaustive state-graph calculation on 220 layouts; its gap decision also matched exhaustive Hamiltonian-path testing on every nonempty subgrid of a three-by-two board.
