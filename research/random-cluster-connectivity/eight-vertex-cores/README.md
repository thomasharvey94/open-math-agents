# Joint connectivity on finite network cores and on graphs built from them

Two service pairs can have strongly dependent reachability even when individual switches are independently proposed. Conditioning on a radial operating state changes the distribution of the switches. This note proves positive association of two service-connection events for a class of such models. It treats arbitrary edge weights and arbitrarily large systems assembled from the specified blocks.

[Çiçeksiz and Ravichandran, §6, Conjectures 6.2 and 6.3](https://arxiv.org/html/2610.00549v1#S6) ask for the result on **every** finite graph, for the weighted forest model and the random-cluster model with $0<q<1$ respectively. Those general conjectures remain open here. The [Left to Solve physics contract](https://lefttosolve.com/physics/p/random-cluster-connectivity-positive-correlation) asks for a proof or counterexample to the full random-cluster statement. This is a partial research result. Earlier [upstream statement submissions](https://github.com/lefttosolve2/open-math-agents/pull/217966) concern the full conjecture.

## Results

Let $Z=\sum_{A\subseteq E}q^{k(A)}\prod_{e\in A} z_e$, where $k(A)$ counts connected components, including isolated vertices. Take $z_e>0$, $0<q<1$. For events $X=\{a\leftrightarrow b\}$, $Y=\{c\leftrightarrow d\}$ let $\Gamma=Z^2[\Pr(X\cap Y)-\Pr(X)\Pr(Y)]$.

1. On every graph of at most **eight vertices**, $\Gamma\ge0$ for any two terminal pairs. They may share a terminal. In fact, after setting $q=(1+t)^{-1}$ the polynomial $q^{-2|V|}\Gamma$ has nonnegative integer coefficients jointly in $t$ and all individual activities $z_e$.
2. On at most **seven vertices**, even the raw polynomial $\Gamma$ in $q$ and all $z_e$ has nonnegative coefficients. A specific eight-vertex, twelve-edge graph has a negative raw coefficient. Thus eight is the first order at which this stronger coefficient criterion can fail.
3. The probability inequality holds for arbitrary two-port substitutions in an eight-vertex core, for service pairs on the retained vertices. It holds for **all** choices of four terminals on graphs of arbitrary size in which each biconnected block has cycle rank at most three. It also holds if each biconnected block has at most eight vertices, even when its cycle rank is larger.
4. For each of these graph classes and the indicated terminals, arbitrary positive edge fugacities in the **weighted forest law** also satisfy $\Pr(X\cap Y)\ge\Pr(X)\Pr(Y)$. This follows by a finite-volume limit.

### Example for an analyst of radial switching configurations

Propose closures for each switch independently with probability $0.9$, then retain only snapshots containing no cycle. Conditional on retention, a forest $F$ has probability proportional to $9^{|F|}$. The same argument with unequal probabilities gives fugacity $p_e/(1-p_e)$ on each switch. This conditioning is an explicit modelling assumption; an actual dispatch policy can assign different weights.

Consider eight buses and ten switches arranged in three quadrilateral loops, with edges $01,12,23,03,24,45,35,46,67,57$. Monitor service from 0 to 6 and from 1 to 7. Each service has availability $150056631/184868978$, about 81.169%. The product lower bound certifies **at least 65.884%** joint availability, enough for a 65% target. The model-free Fréchet lower bound from the same marginals is only 62.338%. An independent enumeration of all 1,024 snapshots gives joint availability $69382575/92434489$, about 75.061%. This example uses specified population probabilities. Estimates from a finite inspection sample require their own uncertainty bounds. [Exact circuit calculation](circuit.py)

The $0<q<1$ law also has a sampling interpretation. Start from independent switches of odds $z_e$. Suppose every island independently passes inspection with probability $q$ after a configuration is selected, and retain only snapshots in which all islands pass. The retention probability is $q^{k(A)}$, giving precisely the random-cluster measure above.

## Coefficient reduction

Write $X_A,Y_A\in\{0,1\}$ for the two service indicators and $w(A)=q^{k(A)}\prod_{e\in A}z_e$. Symmetrizing two copies gives
$$\Gamma=\tfrac12\sum_{A,B} w(A)w(B)(X_A-X_B)(Y_A-Y_B).$$
Each edge activity in this polynomial has degree 0, 1 or 2. Fix a target activity monomial. Delete all degree-zero edges, contract the degree-two edges in both copies and carry the terminals to their quotient vertices. Contracting a common edge does not change either component count or either connectivity indicator for these configurations. The remaining single-occurrence edges are coloured red or blue independently in the sum, with every edge assigned to exactly one copy. An identified terminal pair has constant indicator and zero contribution.

Contraction can produce loops and parallel occurrences among these single edges. A loop has two possible colours and affects neither components nor connectivity, giving a factor of two. For a parallel class of $j\ge2$ edges between distinct vertices, the two monochromatic colourings give the ordinary two colour choices for a **single** replacement edge. Each of the $2^j-2$ mixed colourings joins its endpoints in both copies, so contract those two vertices and remove the class. This is a sum of contributions with nonnegative integer multipliers. Each step decreases the remaining number of edges (or vertices). It preserves the unnormalized powers $q^{k(A)+k(B)}$. For the transformed polynomial, reducing from $n$ to $n'$ vertices multiplies the normalized coefficient by $(1+t)^{2(n-n')}$, again coefficientwise nonnegative.

It therefore suffices to check every **simple** graph $S$ with at most $n$ vertices with all its edges occurring exactly once, and all pairs of connectivity queries. Conversely a negative single-occurrence coefficient on a simple graph is a negative raw coefficient for that graph. Multiple edges or zero activities are also permitted by the proof.

## Finite certificate

For each isomorphism class of labelled simple edge sets on $n$ vertices, choose one representative $S$. Each colouring $A\subseteq S$ induces two connectivity partitions $P=P(A)$ and $Q=P(S\setminus A)$. List the binomially many candidate pairs of vertices and write $g(P)$ for their vector of connectivity indicators. Set $d=g(P)-g(Q)$. For $h=2n-|P|-|Q|$, accumulate
$$M_h=\tfrac12\sum_{A:\ 2n-|P|-|Q|=h} dd^\mathsf T.$$
This is an **entrywise** sign test; positive semidefiniteness alone would not give the required sign of an off-diagonal entry. Exchanging red and blue leaves the outer product unchanged. The implementation sums one copy of each exchange using ordered partition codes, and ignores equal partitions, for which the outer product is zero.

The raw single-occurrence coefficient matrix is $\sum_h M_h q^{2n-h}$. For every graph on two through seven vertices the program verifies nonnegativity of every entry of every $M_h$. The transformed matrix is $\sum_h M_h(1+t)^h$. For every graph on two through eight vertices the program checks
$$\sum_{h\ge j}{h\choose j}M_h\ \ge_{\rm entrywise}\ 0\qquad (0\le j\le 2n).$$
All vertex pairs, including coincident or overlapping query pairs, are included. Testing one representative under every vertex permutation suffices because relabelling permutes the rows and columns of each matrix.

| Vertices | Isomorphism classes checked | Nonzero transformed coefficients across all ordered query pairs |
|---:|---:|---:|
| 2 | 2 | 2 |
| 3 | 4 | 59 |
| 4 | 11 | 1,027 |
| 5 | 34 | 14,001 |
| 6 | 156 | 220,081 |
| 7 | 1,044 | 4,139,616 |
| 8 | 12,346 | 116,309,180 |

The verifier generates its graph representatives and connected partitions from scratch. Adding the high edge bit either leaves the partition unchanged or merges the endpoint classes of the graph with that bit removed. The isomorphism sieve ranges over all simple-graph bit masks and marks the images of each retained representative under all $n!$ vertex permutations. No graph catalogue is trusted. At most $2^{28}$ colourings occur at order eight. Each entry of a raw signed accumulator has absolute value at most this count; the absolute sum after binomial weighting is at most $2^{28}2^{16}<2^{63}$. The index bounds and the separate signed-32-bit multiplicity bound are checked. There is no floating-point step in the sign test.

### Where raw positivity first fails

Use the eight vertices $0,\ldots,7$ and edges $02,03,06,07,12,13,16,17,24,25,34,35$. Ask for connectivity of pairs $(4,5)$ and $(6,7)$. The coefficient of the product of **all twelve different edge activities**, each to degree one, in the unnormalized $\Gamma$ is
$$16q^4-20q^5+22q^6+31q^7+10q^8+q^9.$$
The coefficient of $q^5$ is negative. This does not contradict the connectivity inequality: for example $16-20q+22q^2$ is strictly positive for real $q$ by completing the square. The finite certificate and contraction reduction establish minimality in vertex count for the negative joint coefficient. The original paper discusses coefficient strengthenings for the forest model; the example here concerns powers of the **random-cluster component parameter jointly with the activities**.

## Gluing and unbounded-size consequences

**Two ports.** Replace an edge $uv$ by a network which touches the rest of the graph only at $u,v$ and contains no protected terminal in its interior. For each internal edge set let $k_{\rm int}$ count components meeting neither port. Sum $q^{k_{\rm int}}\prod z_e$ separately when the ports fail to communicate and when they do, obtaining $W_0,W_1$. The reduced edge has activity $W_1/W_0$ and contributes an overall factor $W_0$ to every marked partition sum. This follows by counting the port-containing components in the remaining graph with the effective edge absent or present. Here $W_0>0$ since the empty internal edge set disconnects distinct ports, and $W_1>0$ when the gadget has some port-to-port path. A gadget without such a path may be removed. Disjoint such substitutions preserve all terminal events on the retained graph.

**Blocks.** Graphs that meet only at an articulation vertex satisfy $k(A_1\cup A_2)=k(A_1)+k(A_2)-1$, so their normalized edge laws are independent. Applying this over the block-cut tree gives independent blocks, treating bridges as blocks. A service connecting $a$ to $b$ is the intersection of one local port-to-port connection in each block on their block-tree route. In each block shared by two services invoke the local joint bound; in the other blocks use their single marginal. Multiplying these inequalities gives the bound for the full graph. Disconnected endpoints or a trivial local query are immediate cases.

In a biconnected block with cycle rank $g\ge1$ every vertex has degree at least two and $\sum_v(\deg v-2)=2g-2$. At most four local entry and exit ports are protected by the two routes. Keep those ports and every vertex of degree at least three and suppress the unprotected degree-two chains using the two-port reduction. At most $4+(2g-2)$ vertices remain. A cycle with two or more protected ports decomposes into the arcs between successive ports. A block where no nonconstant local question is asked needs no check. Parallel arcs are two-port networks as before. Thus $g\le3$ entails a core with at most eight vertices. Whole networks may contain an unlimited number of blocks and independent cycles.

**Strictness for $0<q<1$.** On the stated block classes, two nontrivial services with disjoint block routes are independent. When their routes share a biconnected block or a bridge they are strictly positively correlated. For an unreduced biconnected core, in independent bond percolation at $q=1$, every edge of the block can influence the connectivity of any two specified distinct ports. Indeed, add an auxiliary edge between the ports; any two edges of a biconnected graph lie on a common cycle (also valid for parallel pairs). Removing the auxiliary edge gives a simple path through the chosen edge. Configurations with just this path open apart from the tested edge occur with positive probability. For either service the conditional success probability therefore rises strictly when that edge opens. The conditional covariance given that edge is nonnegative by Harris's inequality for independent bits, so the law of total covariance gives a strictly positive total. A shared bridge has the same conclusion directly. Suppressing degree-two chains in such a shared block preserves biconnectivity of the multigraph core or leaves two ports with parallel edges; parallel simplification preserves a shared possible path. At fixed positive effective activities the nonnegative transformed polynomial has a strictly positive value at $t=0$ by that independent-edge argument. It remains strictly positive for $t>0$, even if the particular effective activities were calculated at the desired $q$. All other required local marginals are positive, so multiplication preserves strictness globally. The independent-block conclusion also covers arbitrary non-overlapping edge gadgets; the strictness assertion refers to block routes of the specified core decomposition.

**Forest limit.** Put $z_e=q w_e$ with fixed positive $w_e$. Dividing each unnormalized weight by $q^{|V|}$ leaves $q^{|A|-|V|+k(A)}\prod_{e\in A}w_e$. The exponent is the cycle rank of the spanning subgraph. As $q\downarrow0$ only forests survive, and the empty forest ensures a positive limiting normalizer. Taking the limit in the proved probability inequality gives the forest claim.

## Reproduction and formal scope

* Run `python -I certificate.py` with Python 3 and NumPy to check every order through eight. Passing an integer from 2 to 8 limits the maximum order.
* Run `python -I independent.py` using the standard library for an independent direct product expansion on $K_5$ that includes repeated-edge monomials, and all 4,096 red/blue splits of the eight-vertex obstruction.
* Run `python -I circuit.py` for the exact joint probabilities in the switching example.
* [FourStation.lean](FourStation.lean) is a separate Lean proof for four vertices, with all six activities arbitrary and nonnegative. It enumerates the 64 actual edge configurations, decides service using the five possible simple paths between two specified vertices, counts components by their least representative and proves $Z_{11}Z_{00}-Z_{10}Z_{01}\ge0$ by polynomial normalization. Its axiom audit lists `propext`, `Classical.choice` and `Quot.sound`. The eight-vertex computation and gluing theorems have the executable and written proofs above.
