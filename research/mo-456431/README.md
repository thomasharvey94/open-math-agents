# Can a mesh Laplacian decide collision?

Two copies of a bounded mesh can coincide or lie arbitrarily far apart while retaining identical graph Laplacians. A collision system needs their positions in a common coordinate frame. If it also has a spectral approximation of each embedded surface and a bound on the omitted coefficients, it can certify which pairs are safely separated. [Original question by HeyoItsMateo](https://mathoverflow.net/questions/456431/graph-laplacians-riemannian-manifolds-and-object-collisions)

## What contact means

The underlying object is the union of its closed triangular faces in three-dimensional space. Contact means that the two surfaces share at least one point. A transverse intersection of two faces can be a line segment, and a shared vertex also counts. A positive-area overlap would miss both. One closed solid can lie strictly inside another while their surfaces remain disjoint. A collision test for solid interiors needs a containment step as well.

`Intrinsic.lean` proves that every pairwise distance is translation invariant and that a graph Laplacian whose fixed edge weights may depend on edge lengths is translation invariant. No rule using just two such matrices can decide surface contact across all translations of a nonempty bounded surface.

## The exact uncertainty calculation

Let X₀ be the retained embedded vertex positions, including world pose. The omitted displacement field is ΦΛ⁻¹ᐟ² C, with one row of C per omitted mode and three columns for spatial coordinates. The positive diagonal entries of Λ weight the squared coefficients, and the stored bound is ‖C‖F ≤ E. The graph Laplacian eigenvalues are one choice of weights. Retain modes with zero weight, including all component translations, or assign them a separate positive weight.

For a barycentric sample u on a face, let x₀(u) be its nominal position and a(u) be the same barycentric interpolation of the rows of ΦΛ⁻¹ᐟ². All possible positions of that sample fill the closed ball with center x₀(u) and radius r(u) = E ‖a(u)‖₂. The upper bound is Cauchy–Schwarz. For displacement d in the ball and nonzero a, the rank-one matrix C = aᵀd / ‖a‖₂² attains d. A zero row permits only zero displacement.

For two meshes with **independent coefficient choices**, contact is possible exactly when there are samples u, v on the two meshes satisfying

```text
distance(x₀(u), y₀(v)) ≤ rA(u) + rB(v).
```

One coefficient matrix must describe the entire first mesh and another the entire second. The rank-one construction produces those global matrices for the chosen witness pair. Different samples generally cannot realize independently prescribed displacements under one shared matrix. Coupled deformations, known constraints on the coefficient orientations and self-contact of a single deforming object require a joint uncertainty model.

The rigorous decision is about the existence of a contact among admissible deformations. A true inequality can leave actual contact undetermined when only approximate positions are available. The theorem quantifies over whole faces. It supplies no general constant-time evaluation of that search.

`FaceBounds.lean` proves that the sample radius is bounded by the barycentric average of the three vertex radii. Thus a face's axis-aligned box can enclose the nominal vertices expanded by their individual radii. Disjoint boxes certify separation. The module also proves that splitting the omitted modes into bands yields the bound ∑ᵦ Eᵦ ‖aᵦ(u)‖₂. This lets a compressor retain a few more energy measurements and tighten the test without transmitting the omitted coordinates.

## Utah Teapot benchmark

The benchmark moves a radius-0.32 icosphere through 105 poses around the **Utah Teapot**, originally developed by Martin Newell at the University of Utah. The included 28-patch Bézier data comes from the university’s archive. After tessellation and welding there are 495 vertices and 896 faces on the teapot, and 162 vertices and 320 faces on the icosphere. Positions lie on an integer grid with spacing 10⁻⁶ model units. [University of Utah model, provenance and reuse terms](https://graphics.cs.utah.edu/teapot/) · [Archived model files](https://users.cs.utah.edu/~dejohnso/models/teapot.html)

A conventional axis-aligned bounding-volume hierarchy over the full triangles finds **44 contacting and 61 separated poses**, with 15,620 node-pair checks and 1,713 triangle-pair checks. The triangle separating-axis predicates use arbitrary-precision integers. The test suite includes transverse intersection, isolated vertex contact, coplanar cases and strict solid containment. It also cross-checks three poses by enumerating all overlapping face boxes without a hierarchy.

| Retained modes, teapot / icosphere | Tail budget | Certified clear out of 61 | Clear poses sent to fallback | Contacting poses incorrectly cleared |
|---|---|---:|---:|---:|
| 12 / 12 | One for all omitted modes | 0 | 61 | 0 |
| 140 / 142 | One for all omitted modes | 1 | 60 | 0 |
| 140 / 142 | Bands of approximately 8 | 17 | 44 | 0 |
| 240 / 150 | Bands of approximately 8 | 31 | 30 | 0 |
| 410 / 150 | Bands of approximately 8 | 50 | 11 | 0 |

At the same retained ranks of 140 and 142, separate band budgets clear 16 additional poses. The full-resolution hierarchy remains a useful baseline when it is available. The highest-rank example retains most of the original geometry; these counts alone establish no latency or memory advantage. Overlapping proxy boxes trigger fallback.

The script computes spectral coefficients numerically and preserves repeated eigenspaces at each cutoff. It rounds each proxy vertex to the grid, rounds its radius outward, and verifies **for every vertex with integer arithmetic** that this ball contains the corresponding full-resolution vertex. This directly checks conservative enclosure for the actual benchmark geometry despite floating-point eigensolver error. The script also constructs a boundary-attaining rank-one coefficient matrix and checks its action numerically.

Prior work uses subspace deformation and Laplacian-based energy to cull **self-collision** tests. Here the exact attainable balls concern two independently truncated embedded meshes. [Barbič and James, Subspace Self-Collision Culling](https://www.cs.jhu.edu/~misha/ReadingSeminar/Papers/Barbic10.pdf) · [Zheng and James, Energy-Based Self-Collision Culling for Arbitrary Mesh Deformations](https://graphics.stanford.edu/~djames/publication/energy-based-self-collision-culling-for-arbitrary-mesh-deformations/)

## Replay

With a built Mathlib Lake project, run the following from this directory. The pinned replay used Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
bash check.sh /path/to/built/lake/project
python benchmark/replay.py
```

The first command writes its Lean outputs to a new temporary directory. An optional second argument selects a reusable directory. The second command requires NumPy and SciPy. The recorded run used Python 3.13.12, NumPy 2.4.4 and SciPy 1.17.1. It reads the included data file offline and prints the comparison in `benchmark/results.json`. The optional `--output FILE` argument saves a fresh copy.

The official statement in `statements/mo-456431.lean` has the required placeholder. Its complete proof is `proofs/mo-456431.lean`. The checker verdicts are in `statement-verdict.json` and `proof-verdict.json`. To regenerate those with a built pinned Git checkout and the upstream checker sources, run

```sh
bash project_check.sh /path/to/built/lake/project /path/to/open-math-agents
```
