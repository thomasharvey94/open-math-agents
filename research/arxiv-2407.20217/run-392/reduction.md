# The four parts of the Petersen network reduction

The reduction proves that the following four statements together imply the exact upstream conjecture for all multigraphs, including loops, parallel links, and every interior survival probability.

| Step | What the statement requires |
|---|---|
| H1 | For ten or more sites, strictly improve a graph for all interior probabilities, or represent its reliability by the seven deletion coefficients of a three-edge-connected cubic network on ten vertices and fifteen edges. When the representative is a positive Petersen subdivision, recover bijections of the original physical vertices and links. |
| H2 | For every nonnegative integer length allocation totaling at least fifteen on every eligible cubic kernel, either it is a positive balanced Petersen allocation up to relabeling, or one feasible balanced Petersen allocation improves all seven integer counts weakly and at least one strictly. One layout must meet all seven comparisons. |
| H3 | Realize every positive Petersen length allocation as a connected physical graph with its prescribed link count and seven-term reliability polynomial. |
| H4 | For one through nine sites, classify a connected graph as a balanced weak subdivision or strictly improve its vector of connected-subset counts. The improving graph may depend on the input, which permits the two six-site candidates. |

The reduction proves the passage from strict count dominance to strict reliability at every interior probability, and transports a positive labeled Petersen representative to the original graph's precise balanced-subdivision predicate. The official local checker accepted the implication with the three standard Lean axioms. The individual hypotheses are separate proof obligations. [Reduction](reductions/arxiv-2407.20217.R1.lean) · [Checker verdict](reduction-verdict.json) · [Upstream statement](upstream.lean)

To reproduce the local verdict, set `OMA_CHECKER` to a checkout of [the project checker at da387c5b](https://github.com/lefttosolve2/open-math-agents/tree/da387c5b9458134def1b3c5a9e160c8bfbc83a9f) and `MATHLIB_PROJECT` to a built Git checkout of its pinned Lean/Mathlib project. Put the pinned Lean toolchain on `PATH`, then run `bash check_reduction.sh`. The same two environment variables work for the [standalone realization proof](../dec11-reliability-official-h3/README.md). Run `python assemble.py --check` in that proof's directory to compare the published bytes to the modular sources without rewriting them.
