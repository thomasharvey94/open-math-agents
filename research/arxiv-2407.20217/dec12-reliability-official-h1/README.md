# From a physical network to fifteen weighted links

[H1 proof](proofs/arxiv-2407.20217.R1.H1.lean) · [Local checker verdict](proof-verdict.json) · [Proposed parent](../run-392/reductions/arxiv-2407.20217.R1.lean) · [Parent receipt](https://lefttosolve.com/api/submissions/d6b1b447a799d5f72d651331)

The project checker accepted this proof locally against the exact proposed reduction. The parent receipt and the local checker are separate records. The full optimization claim also needs H2, H3 and H4.

For every connected undirected multigraph on at least ten sites with five more links than sites, one of the following holds.

* Another design strictly improves all-site connectivity probability throughout the open interval of common independent link survival probabilities.
* A ten-junction cubic graph with fifteen nonnegative integer lengths reproduces the original reliability polynomial. It stays connected after any two link removals. When it is Petersen with positive lengths, actual site and link bijections exhibit the original graph as the corresponding subdivision.

The second alternative is a representation theorem. It does not assert that every such graph is Petersen. In the first alternative, the new design may require different physical routes.

## Argument

The [modular proofs](../dec11-petersen-formal/) use the graph definitions of the project. The reduction follows the distillation approach of [Landgren and Steif](https://arxiv.org/abs/2407.20217).

1. A bridge can be relocated onto a redundant link. Every old working state still works, and at least one new state works.
2. Otherwise group links by which pairs disconnect the network. Keep one representative per class and contract the others. The class size counts the choices of a single failed link. Two failures in one class already disconnect the network.
3. If a junction has more than three incident ends, split off two ends and add a zero-length link. A cut argument supplies a choice that preserves connectivity after two failures. A zero-length link contributes zero weight to any deletion containing it. Contracting it therefore recovers each weighted count. Iterating the split gives the cubic model.
4. If the model has only positive lengths, no auxiliary link was needed. Each group can be traced from junction to junction with every physical label exactly once. Counting the intermediate sites and using connectivity proves the site map bijective as well.

## Replay

In the same directory structure, run `python assemble.py --check` to compare with the modular sources. Use `bash check_h1.sh` in the project environment with Lean 4.33.1, the pinned Mathlib checkout in MATHLIB_PROJECT, the statement and reduction in OMA_REDUCTION, and the project tools and data in OMA_CHECKER. The checker stages a temporary checkout and writes a fresh verdict. Its three warnings concern unused section assumptions.

| File | SHA-256 |
|---|---|
| Statement | `23df467a5d787a09bdc48bc5844a62a2e04cd0f252a201a000773daa67aec4b1` |
| R1 | `aa7f7b5dec24ff6db610b32c58061a61c8bcb4519be006f8155d156a3050238a` |
| H1 | `f27c4e9dbd77a8ef6d734f36d9cacc37ca71261145f4eaffdca1cf8fbe0e699f` |
