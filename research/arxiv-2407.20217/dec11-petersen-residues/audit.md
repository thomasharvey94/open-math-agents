# Equality and scope of the Petersen classification

## From arbitrary networks to cubic representatives

The source maximizes connectivity of **all** vertices of a connected undirected multigraph with $m=n+5$ and identical independent link-survival probabilities $0<p<1$. In particular, the relay vertices on subdivided links must stay connected. At $p=1$ every connected graph ties, and at $p=0$ all graphs with at least two vertices tie. With one terminal the sole six-loop graph has reliability one for all $p$. [Landgren and Steif, sections 2 and 10.2](https://arxiv.org/html/2407.20217v2#S10.SS2)

* For $n\ge2$, any bridge is strictly improvable at all interior probabilities by Proposition 2.2. A loop can also be strictly improved by replacing it with a parallel copy of an edge of a chosen spanning tree. Coupling the old loop with the new link improves the event that the remaining surviving links are exactly that tree with its chosen edge absent, and the replacement survives. All states keep their old connectivity or improve. [Landgren and Steif, Proposition 2.2](https://arxiv.org/html/2407.20217v2#S2.SS3)
* For every bridgeless multigraph their Proposition 5.1 and Theorem 5.2(b) supply an equally reliable graph with a three-edge-connected cubic weak distillation. The theorem explicitly includes graphs with cutvertices. Handshaking and excess give 10 vertices and 15 edges in this kernel. A loop at a cubic vertex leaves only a single outgoing edge; a double edge between two cubic vertices leaves at most two edges from the pair to the rest. Both contradict three-edge connectivity on ten vertices. Thus all kernels are simple. Section 5.2 records fourteen such classes. [Landgren and Steif, Section 5.2](https://arxiv.org/html/2407.20217v2#S5.SS2)
* On a valid weak subdivision, the set of contracted kernel edges forms a forest. An intact chain with one failed link still connects every interior vertex to one of its ends. A chain with two failed links leaves an isolated segment. Contracting intact zero chains does not alter connectivity of the surviving kernel. Hence connected-deletion counts are precisely the cographic polynomials used in the certificates. Relaxing the upper-bound calculation to **all** nonnegative lengths, even those allowing formal zero cycles, cannot exclude any realizable graph.
* For $m\ge15$ every balanced witness has strictly positive lengths. At fixed $m$, the two-deletion coefficient is strictly smaller for an unbalanced allocation on any admissible kernel. If the other counts are all weakly smaller than one common attainable witness, this is enough for strict loss at every interior $p$. On the thirteen other kernels, every *balanced* allocation has a strictly smaller sixth coefficient than the indicated common template. This distinction supplies strictness if the finite upper certificates use weak inequalities. Inspecting the saved finite results gives 458 distinct input records and exactly those same 458 successful output records. [Other kernels](../dec11-other-residues/README.md) · [Balanced other-kernel check](../dec11-petersen-density/kernel_ties.py)
* If the representative is a positive-length subdivision of the cubic Petersen graph, Case 1 of the proof of Theorem 5.2(c) gives a singleton equivalence class up to isomorphism. This step transfers the structure to **the original** network. For $6\le m\le14$, contractions occur and this singleton conclusion does not follow. The direct exhaustive classifications up to nine terminals remove this issue. The two maximizing six-terminal designs, and all other required small maximizing designs, have explicit balanced Petersen contraction witnesses. [Proof of Theorem 5.2(c)](https://arxiv.org/html/2407.20217v2#S5.SS2) · [One through five terminals](../dec11-reliability-small/README.md) · [Six](../dec11-six-terminal/README.md) · [Seven](../dec11-reliability-seven/README.md) · [Eight and nine](../dec11-reliability-eight-nine/README.md)

## Which designs can actually tie?

For $q\ge1$, the relative position of the long edges is an orbit under the 120 Petersen automorphisms. Suppressing degree-two vertices recovers the kernel and all chain lengths. Therefore distinct orbits represent distinct graph isomorphism types, including when $q=1$.

The [equality verifier](equality.py) enumerates eligible sets by rejecting any deletion mask containing an entire vertex cut, computes their intersection-size histograms against each long-edge orbit, and evaluates seven successive integer values of $q$. Their finite differences give all Newton coefficients exactly, since the counts have degree at most six. Every nonlisted orbit is dominated term by term in this Newton basis by one of the listed profiles, with at least one strict coefficient. For $q\ge7$ every Newton weight through degree six is positive. For $1\le q\le6$ the checker compares actual counts and verifies there is no additional undominated orbit. In particular, equality of counts at a single small integer scale is covered in this check.

For the two-row residues, let $\Delta_k$ be the first representative's connected-deletion count minus the second's. The first row always has $\Delta_0=\Delta_1=\Delta_2=0$ and $\Delta_3,\Delta_4,\Delta_5>0$. For $r=6,9$, $\Delta_6<0$ for all $q\ge1$. For $r=5,7$, $\Delta_6<0$ only at $q=1$ and is strictly positive thereafter. The verifier proves these signs for all $q$ using exact Newton coefficients. Where $\Delta_6<0$, the probability difference has the sign of

$$\Delta_3 s^3+\Delta_4 s^2+\Delta_5 s+\Delta_6,\qquad s=p/(1-p).$$

This cubic is strictly increasing for $s>0$. It starts negative and tends to positive infinity. There is exactly one crossover, where the two representatives tie. For smaller survival the second wins and for larger survival the first wins. Thus on positive-length networks, all optima are unique up to isomorphism except for precisely these crossing probabilities.

| Residue | First representative mask | Second representative mask | Scales with a switch |
|---:|---:|---:|---|
| 5 | 852 | 1,362 | $q=1$ |
| 6 | 1,818 | 3,736 | all $q\ge1$ |
| 7 | 1,948 | 3,768 | $q=1$ |
| 9 | 5,877 | 7,898 | all $q\ge1$ |

Mask indices use lexicographic NetworkX edge order. These masks give optimum representatives. The different list in the radial certificate supplies common attainable reference allocations for excluding unbalanced competitors.

For both residue families that switch at every scale, the crossover approaches a common engineering threshold. Let $p_q$ be its physical single-link survival. In the binomial-basis differences in [the profile table](../dec11-petersen-density/frontier.json), the leading ordinary powers of $\Delta_3,\Delta_4,\Delta_5,\Delta_6$ are respectively $q,6q^2,11q^3,-20q^4$ for both $r=6$ and $r=9$. Substituting $s=qy$ into the preceding cubic and dividing by $q^4$ gives a polynomial tending coefficientwise to $h(y)=y^3+6y^2+11y-20$. Its unique positive root is $y_*=1.0749617461\ldots$. Monotonicity and the opposite signs at $y_*-\epsilon,y_*+\epsilon$ show that $p_q/[q(1-p_q)]\to y_*$. Consequently

$$q(1-p_q)\longrightarrow 1/y_*=0.9302656616\ldots,
\qquad p_q^q\longrightarrow e^{-1/y_*}=0.3944489065\ldots.$$

The last quantity is the chance a typical $q$-link corridor survives end to end at the crossover. It is an asymptotic operating threshold; the exact finite-length decision still uses the cubic.

## Published related results

Landgren and Steif already proved the six-terminal large-$p$ optimum and showed that it loses at sufficiently small $p$. They also cite prior simple-graph optimality of the unsplit Petersen graph. Pablo Romero subsequently proved the absence of a uniformly most reliable **simple** graph when $n=15s+4$, $m=15s+9$, for each positive integer $s$. This covers the nonexistence assertion at residue 9. The present classification supplies an explicit optimum for every interior probability and permits multigraph competitors. [Landgren and Steif, Proposition 10.5](https://arxiv.org/html/2407.20217v2#S10.SS2) · [Pablo Romero, *Infinitely Many Counterexamples to Conjectures by Boesch and Ath-Sobel*, Networks 87, 247–256](https://doi.org/10.1002/net.70022)
