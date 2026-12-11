# Seven terminals and twelve independent links

The complete bipartite graph $K_{3,4}$ is the **unique optimal topology up to relabeling for every link survival probability $0<p<1$**. It partitions the seven terminals into groups of three and four and connects every pair in opposite groups. All terminals must stay connected, all links have identical independent survival probabilities and physical links may be parallel. The exact certificate covers one finite case of Landgren and Steif’s Conjecture 2. [Source and model](https://arxiv.org/html/2407.20217#S10.SS2)

For the winner, the counts of connected spanning edge subsets of sizes 6 through 12 are **432, 612, 456, 216, 66, 12, 1**. Thus its connectivity probability is the sum of these counts times $p^s(1-p)^{12-s}$. Every other connected loopless multigraph has a weakly smaller count at each size and a strictly smaller count at some size. Since all the probability factors are positive in the interior, there are no interior ties. At $p=0$ or $1$ all connected designs tie.

## Reproduction and two independent calculations

Run `python verify.py` using standard Python 3.10 or later. The optional `--histograms output.json` exports the histogram indexed by the seven surviving-edge counts, both by isomorphism class and by labeled vertex assignments. Every surviving edge copy is counted separately. [Verifier](verify.py)

Vertex augmentation generates all multigraphs, keeping disconnected intermediate graphs. It suffices to append a vertex of maximal degree, because removing such a vertex from any target gives a parent in the preceding enumeration. Canonicalization sorts vertices by their invariant incident-edge multiplicity multisets and takes the lexicographically smallest adjacency encoding under all within-group permutations. The number of minimizing permutations is the automorphism group order. Both total labeled counts are compared to a separate recurrence on the size and edge count of the component containing vertex zero.

| Count | Connected | All loopless |
|---|---:|---:|
| Isomorphism classes | 38,201 | 58,464 |
| Vertex-labeled multigraphs | 155,869,014 | 225,792,840 |

For every connected class the verifier performs two exact calculations.

1. **Partition inversion.** For each of the 877 vertex partitions with $b$ blocks and $h$ internal edge copies, add $(-1)^{b-1}(b-1)!\binom{h}{s}$ to the size-$s$ count. This is Möbius inversion on the refinement order of the component partition.
2. **Induced-set recurrence.** For each nonempty vertex set $S$, let $A(S)=(1+x)^{e(S)}$ count all edge subsets of its induced graph, including the empty edge subset. To get its connected subset polynomial $F(S)$, subtract $F(T)A(S\setminus T)$ for every proper subset $T$ containing the least vertex of $S$. The term counts edge subsets whose distinguished component is exactly $T$. The program evaluates at integer $x=1024$ and extracts the base-1024 digits. All coefficients are at most $\binom{12}{6}=924$, so the encoding recovers them without ambiguity.

Both calculations agree on every graph. There are 3,320 different profiles, with exactly one componentwise maximal profile, attained by one graph class. That canonical graph equals $K_{3,4}$. Its 35 vertex labelings independently equal $\binom{7}{3}$. The compact sorted JSON arrays of rows $[C_6,\ldots,C_{12},\mathrm{count}]$ have SHA-256 `c6898c54a1131f60f51809f5f77cb9ddc37d18447c471e545b23d037cf933f77` by isomorphism and `19dca205f828b127275cae38f513137f4abf3fa89f05122cecb648f6d273757a` by vertex labelings.

## Conjecture and scope

Label the Petersen outer pentagon $0,\dots,4$, its inner star $5,\dots,9$, with spokes $(i,5+i)$ and inner star steps of two modulo five. The verifier checks that contracting $(0,1),(3,8),(7,9)$ gives the winning graph. The three contracted edges have length zero, the others length one, as required for a balanced weak Petersen subdivision. The general conjecture addresses every graph size with edge excess five. A related 2026 paper studies structural optimality at fixed redundancy for sufficiently large orders. [Landgren and Steif](https://arxiv.org/html/2407.20217#S10.SS2) · [Brand et al.](https://arxiv.org/html/2603.01256)

The source permits loops. Replace any loop by a copy of an ordinary edge $e$ of a fixed spanning tree. Connectivity weakly increases under a coupling that preserves every link state. It increases strictly when the replacement and the tree minus $e$ survive and all other old links fail. This event has positive probability. Hence allowing loops adds no optimum.
