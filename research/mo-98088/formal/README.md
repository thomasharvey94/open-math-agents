# Population-weighted Euclidean Steiner networks

For N = n + 1 ≥ 2 terminals of total population W, an edge separating mass m from W − m costs its Euclidean length times √(m(W − m)). One terminal is distinguished as the root. Terminal locations and populations are fixed, while the number and locations of junctions may vary. The results apply in every finite Euclidean dimension. [Matteo Mainetti's original question](https://mathoverflow.net/questions/98088)

## Exact optimization

`RoadGlobal.optimal_network` gives a full binary layout whose cost is at most that of every finite rooted network in the model, for every number of comparison junctions and every choice of their locations. `RoadGlobal.least_cost` expresses the result as an attained least element of the set of unrestricted network costs. An optimizer exists in any closed coordinate box containing the terminals. For each fixed topology, `RoadOptimum.convex_cost` proves that the cost is convex jointly in all junction coordinates.

`Network` allows any positive number of outgoing edges at a junction. Its input coordinates may coincide. A terminal at an interior vertex can be represented by attaching a terminal leaf of zero length at that same position. A multiway split can use several binary junctions at the same position. `RoadNormalization.collapse_le` proves that resolving multiple children and straightening unary junctions preserves or lowers cost. `total_collapse` proves that descendant mass is preserved. The finite representation starts with a rooted network and its children. Conversion from a graph library's undirected adjacency structure is outside the Lean development.

`RoadGlobal.canonical_layout` packs the used branching labels into n coordinate slots, independently of how many labels the comparison supplied. A full tree uses n − 1 branch occurrences. `fullTrees n n` covers every full labelled binary topology with this allocation. Its simple height-bounded generator favors a short coverage proof. The numerical solver in the parent directory uses a separate edge-insertion enumeration.

## Certified finite approximation

`RoadGlobal.approximate_network` works with any supplied finite Euclidean δ-net of the terminal box. Minimizing over the finite tree catalogue and grid placements yields a feasible layout whose cost exceeds the true optimum by at most

**δ(2N − 3)W.**

For a desired absolute tolerance ε > 0 and positive populations, one can use δ = ε / ((2N − 3)W). A topology-specific bound in the upstream-format theorem uses 2δ times the sum of all edge prices. Projection into the box never increases an edge length, and rounding changes one edge length by at most 2δ. The proof also establishes that a finite net exists for every positive radius. An implementation can supply a regular lattice net.

## Independent lower bounds

Assign vectors to terminals that sum to zero. If the norm of the combined load on the child side of each cut is at most its price, the sum of the terminal position–load inner products bounds every placement of those junctions from below. The submitted proof establishes this inequality for any topology. `RoadDivergence.work_eq` gives the exact edge-by-edge telescoping identity. The root vector is the negative sum of the other terminal loads.

## Replay

Use a built Lake project with the same Mathlib revision and run

```sh
bash check.sh /path/to/built/lake/project
```

The script takes the Lean executable and dependency paths from that project, creates fresh temporary output, and prints axiom reports. A second argument selects a reusable output directory. The pinned run used Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

`statements/mo-98088.lean` and `proofs/mo-98088.lean` form the upstream-format pair. The statement's required placeholder is isolated from the solution. The official local checker verdicts are in `statement-verdict.json` and `proof-verdict.json`. The supplemental modules use the same checked definitions.
