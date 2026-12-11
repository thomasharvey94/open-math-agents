# Four sites and nine links

Give each pair of sites one link, then double the three links of a path that visits all four sites. Up to relabeling, this layout uniquely maximizes the probability that every site remains connected for each common independent link-survival probability $0<p<1$. Multiple links and loops are permitted in the competing networks. All site failures, geographical constraints and correlated link failures lie outside this model.

For example, at $p=0.9$ the layout keeps all four sites connected with probability $499884777/500000000$, or **99.9769554%**. The counts of connected surviving-link subsets from zero through nine survivors are $0,0,0,51,113,124,84,36,9,1$. Every competing topology has a weakly smaller count at every size. Every topology outside the twelve labeled doubled paths has fewer than 51 connected three-link subsets. Because all surviving-set sizes receive positive probability, the strict inequality holds throughout the interior interval.

## Why the counts cover every graph

For an arbitrary four-site graph with $m$ links, let $l$ count its loops and $c_0,\ldots,c_5$ the numbers of links on the unordered pairs $01,02,03,12,13,23$. A survivor set stays within a vertex partition if all surviving links have both ends in one block. If that partition permits $N$ of the original links, precisely $\binom Nk$ sets of $k$ survivors stay within it.

For each of the seven partitions into two nonempty blocks let $N_\pi$ be its permitted-link count. One partition has all four singletons and permits only loops. The six partitions into three blocks each permit loops and one pair. Therefore the number $C_k$ of sets connecting all sites satisfies

$$
C_k+\sum_{\pi:\,2\ {\rm blocks}}\binom{N_\pi}{k}
       +6\binom lk
=\binom mk+2\sum_{j=0}^5\binom{l+c_j}{k}.
$$

The proof first connects the project's reachability definition to the condition that every proper vertex cut has a surviving crossing link. It verifies the displayed partition identity pointwise for each of the 128 possible subsets of the seven pair/loop categories. It then sums the identity over all $k$-survivor sets. This argument proves the formula for arbitrary $m$. [Lean proof of the partition identity](FourPartitions.lean)

At $m=9$, there are $\binom{15}{6}=5{,}005$ possible integer vectors $(c_0,\ldots,c_5,l)$. A bounded, decreasing-sum enumeration checks each vector in the Lean kernel. It compares all ten coefficients and identifies the twelve choices of which three pairs to double. The maximum layout is also a balanced weak Petersen subdivision. An explicit six-edge forest contracts its ten original vertices into four sites. The verified relabeling preserves arbitrary choices of vertex labels, physical-link labels and edge orientations. [Arithmetic](FourArithmetic.lean) · [Optimality](FourOptimal.lean) · [Relabeling](FourRelabel.lean) · [Petersen contraction](FourCandidate.lean) · [Upstream theorem specialization](FourTerminal.lean)

Run **bash check_four.sh** with the repository's pinned Lean 4.33.1 and Mathlib project. The certificate uses kernel reduction for finite decisions. The printed axioms for the four-site theorem are propositional extensionality, classical choice, and quotient soundness. Landgren and Steif state the general balanced-Petersen question as Conjecture 2. [Original conjecture](https://arxiv.org/html/2407.20217v2#S10.SS2)
