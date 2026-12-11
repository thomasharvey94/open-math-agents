# Which eleven links should connect six sites?

Suppose six sites need to remain mutually reachable. Each of eleven undirected links survives independently with the same probability $p$. Parallel links and loops are allowed. For $0<p<1$, **exactly two designs can be optimal**, up to renaming sites and links. Start from the complete six-site network and omit four links as follows.

| Link survival | Which links to omit | Optimal design |
|---|---|---|
| $0<p<1-1/\sqrt2$ | Two disjoint two-edge paths | B |
| $p=1-1/\sqrt2$ | Either pattern in this table | A and B tie |
| $1-1/\sqrt2<p<1$ | A three-edge path and a disjoint single edge | A |

The changeover is at approximately 0.292893. With $p=1/2$, design A keeps all sites connected with probability $567/1024$, compared with $566/1024$ for B. At $p=0$ all graphs have reliability zero. At $p=1$ every connected graph has reliability one. The classification concerns all-terminal connectivity and assumes equal, independent link survival.

This proves the six-vertex case of Landgren and Steif’s Conjecture 2 by finite computation. Their Proposition 10.5 identifies design A for sufficiently large $p$, gives the two candidates’ spanning-tree counts and describes B as the likely small-$p$ optimum among multigraphs. Myrvold, Cheung, Page and Perry had identified the conflict between small- and large-$p$ optima among simple networks. The project contributor mattk7 previously tested spanning-tree counts on six-vertex multigraphs with minimum degree at least three. The certificate here compares every connected six-vertex, eleven-edge multigraph for every $p$ in the open unit interval, including strict uniqueness on both sides of the changeover. The conjecture for arbitrary vertex counts remains open. [Landgren and Steif, §10.2](https://arxiv.org/html/2407.20217v2#S10.SS2) · [Myrvold et al., *Uniformly-most reliable networks do not always exist*](https://doi.org/10.1002/net.3230210404) · [Earlier project work](https://lefttosolve.com/p/arxiv-2407.20217) · [Project statement](https://github.com/lefttosolve2/open-math-agents/pull/90413)

## Why only two designs can win

Let $C_j(G)$ count the connected spanning edge subsets of size $j$. Parallel edges have distinct identities. Six vertices require at least five links to connect, so independence gives

$$R_G(p)=\sum_{j=5}^{11} C_j(G)p^j(1-p)^{11-j}.$$

Every weight in this sum is positive for $0<p<1$. A graph with all its counts bounded above by another graph's counts, and at least one count strictly less, has strictly smaller reliability throughout that interval.

| Design | $C_5$ | $C_6$ | $C_7$ | $C_8$ | $C_9$ | $C_{10}$ | $C_{11}$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| A | 224 | 370 | 310 | 163 | 55 | 11 | 1 |
| B | 225 | 368 | 309 | 163 | 55 | 11 | 1 |

The finite enumeration below proves that each other loopless connected graph is strictly dominated by A or B in this sense. Only one isomorphism type has each of the displayed profiles. Subtraction and factoring give

$$R_B(p)-R_A(p)=p^5(1-p)^4(1-4p+2p^2).$$

The only zero of the last factor in $(0,1)$ is $1-1/\sqrt2$. It is positive below the zero and negative above it.

A loop cannot occur in an optimizer. Given a connected graph with a loop, select an edge $e$ of a spanning tree and replace the loop by a parallel copy of $e$. Couple the two link configurations by their edge labels. Connectivity can only improve. If the former loop works, precisely the other four tree edges work among the original nonloop edges, and $e$ fails, the replacement reconnects the graph. This event has positive probability whenever $0<p<1$. A graph disconnected even with all its links present has reliability zero.

## Finite certificate

1. Generate all $2^{15}$ simple edge supports on six labeled vertices. Group them under all $6!$ vertex permutations. Retain connected supports containing five to eleven edges. This produces 103 isomorphism classes.
2. On each support with $s$ edges, enumerate the positive compositions of eleven into $s$ ordered parts. They give all possible edge multiplicities. There are 12,215 assignments across the 103 representatives, before removing duplicate multiplicity assignments under support automorphisms. Exactly 5,746 isomorphism classes remain. Expanding the orbits counts 3,385,140 connected vertex-labeled multiplicity assignments.
3. For each class examine all $2^{11}$ subsets of physical links. Map each subset to the simple support of its operating links, look up connectedness by repeated reachability from site zero, and increment the count for that subset's size. This gives 927 distinct coefficient profiles. Comparing all seven integer coefficients yields exactly the frontier shown above.
4. An independent verifier constructs graphs by adjoining a maximum-degree vertex and counts connected subsets by Möbius inversion on vertex partitions. Its entire profile histogram agrees, including the number of isomorphism classes realizing each profile. The SHA-256 of the compact JSON array, omitting its terminating newline, is `5f867fee5adb4493ba75100d5144bf207e6a923b2ca25df59377573502077039`. [Primary enumerator](classify.py) · [Independent verifier](../dec11-reliability-independent/verify.py) · [Complete histogram](profiles.json)

Both winners are balanced weak subdivisions of the Petersen graph. Number its outer pentagon $0,1,2,3,4$, its inner star $5,\ldots,9$ in corresponding spoke order, and join inner indices two steps apart modulo five. For A the quotient labels of the ten vertices in that order are $(2,2,0,0,5,3,1,3,4,1)$. For B they are $(0,0,1,1,5,3,4,3,4,2)$. In each case the four edges with equal endpoint labels form a forest. Contracting them gives the target, with all eleven other edges retained. Equivalently the fifteen chain lengths are four zeros and eleven ones. The verifier reconstructs the contractions.

## Replaying the checks

Run `python classify.py` with Python 3. It regenerates the histogram and checks both undominated profiles, their multiplicities, and their Petersen contraction witnesses. Run `python make_audit.py` to regenerate the Lean literals from that histogram.

[Reliability.lean](Reliability.lean) proves that grouping the connected-subset expression by size gives the coefficient formula, unequal dominated profiles have strictly lower reliability, and the two candidates change order exactly once. [ProfileAudit.lean](ProfileAudit.lean) checks the 927 recorded vectors inside the kernel and proves strict dominance for every recorded vector other than A and B. Graph enumeration, histogram completeness, and identification of the two realizing isomorphism classes use the independent executable certificates. Run `MATHLIB_PROJECT=/path/to/project bash replay.sh` to compile both Lean files against the pinned project and print their axiom audits.
