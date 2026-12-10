# Mac Lane’s planarity criterion on the IEEE 14-bus topology

For the historical IEEE 14-bus test case, a schematic designer can draw every active branch without an unrelated crossing. Two independently checked certificates establish that conclusion. Integer bus coordinates give the drawing directly. Seven binary circulations give a Mac Lane basis in which each branch occurs at most twice. Both certificates are included in `ieee14.py`. They concern the topology of the benchmark and do not model voltages, flows in megawatts, protection settings, physical wire routes or geographic crossings. [University of Washington test case archive](https://www2.ee.washington.edu/research/pstca/pf14/pg_tca14bus.htm) · [Pinned MATPOWER case](https://github.com/MATPOWER/matpower/blob/b6c85b0323d20fb801cab3377c803a285d730847/data/case14.m)

## Existing theorem and author credits

**Saunders Mac Lane** proved the criterion in 1937. **krzysiekb** asked whether flows could determine planarity of a diagram on MathOverflow. **Delio Mugnolo** distinguished the underlying graph from chosen physical flow values in a comment. The formal criterion uses all binary circulations. A particular physical current assignment need not exhibit a basis. The Lean statement covers finite undirected simple graphs, with vertices indexed by `Fin n`. [Mac Lane’s paper](https://doi.org/10.4064/fm-28-1-22-32) · [Original question and comment](https://mathoverflow.net/questions/120211/is-there-a-flow-criterion-for-a-graph-being-planar)

| Upstream part | Author | Provenance |
|---|---|---|
| Original Lean statement with topological drawing and binary circulation definitions | **@romechenko** | [Statement commit](https://github.com/lefttosolve2/open-math-agents/commit/82912b3cfbbd56a49206dd7d8d655fab630f784e) |
| Four-part reduction and its composition theorem | **@laurilehtinen**, receipt 46924 | [Reduction commit](https://github.com/lefttosolve2/open-math-agents/commit/0fecaa679a9e72d62e40e90ea5dd64e39e66ef38) |
| H1, H2, H3 and H4 proofs | **@laurilehtinen**, receipts 46920–46923 respectively | [Four-proof commit](https://github.com/lefttosolve2/open-math-agents/commit/20ec5b0674fa41f752fdd7a0145a709de0442ece) |

Separate public submissions by **@josephabickel** and **@Topgrace** include H2. This replay selects the four files present together at the pinned upstream commit. All root proof content belongs to the authors above. This local companion assembles their existing proof and supplies the topology test. The project desk lists the problem as solved elsewhere. [Alternate H2](https://github.com/lefttosolve2/open-math-agents/pull/228100) · [Batch containing alternate H2](https://github.com/lefttosolve2/open-math-agents/pull/240498) · [Project problem](https://lefttosolve.com/p/mo-120211)

## Replay the Lean assembly

Use Lean 4.33.1 and a built Mathlib checkout at `0df444a360eaa60ab8c11dca51a86af692955474`. The run used formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The script accepts either that project's built checkout or the matching built Mathlib project itself. Python 3, Bash, Git and Lake must be available. [Pinned formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) · [Pinned Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)

```sh
bash check.sh /path/to/built/project /tmp/ieee14-maclane
```

`fetch.py` downloads six individual source files from the immutable revision, checks their SHA-256 values, and retains the original bytes in the output directory's `upstream/` tree. A second run with that directory uses those verified files offline. The four upstream submissions each use the helper namespace `MO120211` and export `OMA.solution`. The staging script renames that one namespace per child and its one export so the files can coexist. The original statement and reduction are byte-preserved. Each child recompiles from source. The root consists of applying the previously proved reduction to its four previously proved arguments. The checker rejects the run unless the root's complete axiom report contains exactly `propext`, `Classical.choice` and `Quot.sound`. The statement's original placeholder supplies its type only. [Pinned upstream tree](https://github.com/lefttosolve2/open-math-agents/tree/fdafb07828e9002f5db19c3c8ac9486b0e45d3c6)

## Replay the application

```sh
python ieee14.py --fetch
```

This standard-library command checks the archived MATPOWER file's SHA-256 and reads its bus and branch tables. The 14 IDs are distinct, all 20 branches are in service, no branch joins a bus to itself, and no unordered bus pair repeats. Subtracting one from each archived bus ID gives the statement's vertex type `Fin 14`; each sorted pair gives exactly one formal edge. Offline, `python ieee14.py --source case14.m` checks a local copy. `python ieee14.py` replays the complete geometric and algebraic checks using the transcribed endpoints.

* **Drawing.** The coordinates are distinct integers. Affine interpolation on each segment is a continuous injective path with the prescribed endpoints. Integer determinants and bounding boxes verify that every edge interior misses every vertex and that the interiors of distinct segments are disjoint. This directly realizes the project's topological `Planar` definition. The coordinates were obtained using NetworkX's planarity and combinatorial-embedding drawing routines; verification uses only integer arithmetic.
* **Flows.** Each binary edge vector is a subset of the 20 branches. An incidence-parity bit per bus tests the formal `IsFlow` condition. The verifier visits all **1,048,576** edge vectors in Gray order. Exactly **128** satisfy all 14 parity checks. These are exactly the distinct XOR combinations of the **seven** supplied cycle vectors, so every flow has a unique coefficient vector over the two-element field. The maximum number of basis vectors using any one branch is **two**. The planar embedding supplied candidate face boundaries; exhaustive verification establishes the algebraic certificate independently.

Lean checks the general theorem assembly. The separate Python verifier checks the finite IEEE instance and its geometric witness, including the graph assumptions required to apply the theorem.

## Testing a proposed schematic edit

Adding a hypothetical straight branch between buses **2 and 7** to the baseline drawing creates exactly one proper crossing. Its intersection with branch **4–9** is **(546/61, 376/61)** in drawing coordinates. A second set of integer coordinates in `ieee14.py` gives a crossing-free drawing of **all 21 branches** after moving buses and redrawing the schematic. This demonstrates both the obstruction in the fixed drawing and the feasibility of the augmented abstract graph. Site positions, electrical feasibility and construction costs would require other inputs.

`layout.py` works on any finite simple graph with specified straight segments and distinct rational vertex locations. Use consecutive 1-based vertex IDs; coordinates may be integers, finite JSON decimals or quoted fractions. For example, save this four-vertex schematic as `square.json`:

```json
{"points":[[0,0],[1,0],[1,1],[0,1]],"edges":[[1,2],[2,3],[3,4],[4,1],[1,3]]}
```

```sh
python layout.py square.json
python layout.py square.json --add 2 4
```

The first command returns a crossing-free certificate. The second identifies the crossing of the two diagonals at **(1/2, 1/2)** and exits with status 1. Loops, duplicate branches and invalid vertex IDs are rejected. Nonincident vertices on edge interiors are reported as well as proper edge crossings. The checker uses exact arithmetic throughout, including for decimal inputs.
