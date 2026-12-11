# Five terminals with ten independent physical links

For a fixed number of working links $k$, let $C_k$ count the sets of $k$ links that connect all five terminals. For the complete graph these counts, in order from zero to ten working links, are

| Working links | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Connected sets | 0 | 0 | 0 | 0 | 125 | 222 | 205 | 120 | 45 | 10 | 1 |

The strong comparison says every other assignment of the ten physical links to endpoints has smaller $C_4$ and at most the displayed count at every $k$. It allows parallel links, self-loops, arbitrary edge labels and independently chosen written edge orientations. Under independent, identical survival probability $0<p<1$, each connected set of size $k$ contributes $p^k(1-p)^{10-k}$. The strict four-link gap therefore makes the complete graph the unique optimal topology.

## Counting the connected sets

The complete graph also maximizes all-site availability when the number of working links follows any distribution and, conditional on that number, the working labels are uniform. A positive probability of exactly four survivors is enough for uniqueness. For example, suppose all ten links are up in 97% of windows and four uniformly selected links work in the other 3%. The complete graph gives **98.7857%** availability, compared with **98.1429%** for a five-site ring with every link doubled. This illustrative failure law gives both networks identical hardware and incident frequencies. [Lean proof for correlated outages](FiveOutages.lean) · [Direct physical-state replay](replay_shocks.py)

Given a partition of the five terminals, count its internal physical links, including every loop, and call that number $a$. Exactly choose(a, k) survivor sets stay within its blocks. Sum these binomial coefficients over all partitions, weighting partitions with one, two, three, four and five blocks by $1,-1,2,-6,24$, respectively. The sum equals $C_k$. The local proof verifies the pointwise indicator identity on all 2,048 subsets of the eleven incidence categories and then sums over the physical survivor sets. [Partition formula](FivePartitions.lean)

For a graph with ten links, a least-degree vertex has at most four incident nonloop links. Label it 0 and sort its four neighbors by their multiplicities. If their sum is $s$, the remaining $10-s$ edges can be allocated across the six other pairs and the loop category in choose(16 − s, 6) ways. The twelve possible sorted rows give 28,787 allocations. For each one the arithmetic certificate checks $C_4,C_5,C_6$ together in base 256. The largest individual binomial coefficient at order ten is 252, so digits cannot spill into adjacent coefficients. At seven or more survivors the complete graph already reaches the binomial upper bound. [Relabeling](FiveSort.lean) · [Integer comparison](FiveArithmetic.lean) · [Coefficient correspondence](FivePacked.lean)

The five-site balanced Petersen witness contracts edges 0, 2, 5, 6 and 14 using outer-cycle, inner-star and spoke order. Its remaining links comprise exactly one copy of each of the ten terminal pairs. Relabeling carries this witness to every complete candidate. [Contraction and transfer](FiveCandidate.lean)

The independent Python verifier enumerates vertex-permutation classes of loopless networks and directly counts connected physical survivor sets. It finds 771 connected classes and 235 distinct survivor-count profiles. [Independent replay and loop argument](../dec11-reliability-small/README.md)

## Lean replay

Run `bash check_module.sh FiveTerminal` with the pinned toolchain and Mathlib checkout. The finite table uses ordinary kernel reduction. `FiveSites.five_terminal` applies to the original graph signature for every interior survival probability. `SmallDominance.h4_through_five` proves the stronger countwise conclusion at all terminal budgets from one through five. Both compiled with only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. [Fixed complete-graph comparison](FiveOptimal.lean) · [Final theorems](FiveTerminal.lean)
