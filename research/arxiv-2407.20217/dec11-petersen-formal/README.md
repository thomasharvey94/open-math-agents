# Lean proofs for the network reliability calculation

The [computer-assisted proof of the full conjecture](../dec11-reliability-result/README.md) uses exact external computations and published graph and matroid theorems. The following parts have also been proved in pinned Lean against the upstream labeled multigraph definitions. Start with the positive-chain polynomial and the integer-search bound if you are continuing the full formalization.

| Component | Formal result |
|---|---|
| [Positive-chain reliability](ChainReliability.lean) | The reliability of the actual labeled network is exactly the polynomial obtained by summing its connected physical deletion counts. Each coefficient is a sum of products of chain lengths over the admissible broken-corridor sets. Applies at every real parameter and in particular to all physical survival probabilities. |
| [Connectivity](ChainConnectivity.lean) | All original and intermediate sites remain connected precisely when every chain loses at most one link and the intact corridors connect the original junctions. |
| [Counting physical failures](ChainCount.lean) | For a specified broken-corridor set, the number of ways to break each once is the product of their lengths. The abstract counting theorem permits zero lengths. |
| [Constructing a layout](Construct.lean) | A balanced positive planner mask yields a connected graph with exactly the claimed number of sites and links. The fifteen planner endpoints match the upstream indexing. |
| [Relabeling](Relabel.lean) | Vertex and link relabeling, including independent reversal of undirected edges, preserves connectivity, all-real-parameter reliability, and the balanced weak subdivision property. |
| [Balancing integer lengths](Balance.lean) | Any unbalanced integral allocation loses at least one outcome in which two different corridors fail. The exact optimum for fifteen chains is attained by the planner's balanced lengths. |
| [Grouped reliability and cuts](../dec11-petersen-density/Counts.lean) | Upstream reliability groups by survivor count. One strict improvement with no other losses gives strictly larger reliability. The cut criterion and the path definition of connectivity are equivalent. |
| [Rational support bound](../dec11-petersen-density/support.md) | Starting from concavity of the polynomial root, the Lean proof derives the actual integer branch-pruning criterion, including zero barycentre, variable coordinate ranges, and gradient ties. |

Run `bash check_chain_reliability.sh` for the integrated positive-chain theorem. The remaining scripts are named after their corresponding files. Set `MATHLIB_PROJECT` to the project's pinned Mathlib checkout and make its Lean toolchain available on `PATH`. The locally checked declarations use only the standard Lean axioms. The complete structural reduction to cubic graphs, the matroid concavity theorem, and the completeness and assembly of the finite certificates are still external ingredients of the full result.
