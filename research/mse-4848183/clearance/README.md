# Travel clearance for an eleven-segment grid scan

Suppose a positioner must visit the 27 sites `{0,1,2}³`. It can retrace a straight run and branch at any physical intersection. Its work envelope is an axis-aligned box that contains the grid. The quantity being minimized is travel beyond the measured sites when the design uses exactly eleven distinct straight segments.

**Clearance criterion.** An eleven-segment covering tree fits in the box if and only if one coordinate axis has at least √2 grid spacings of clearance on **both** sides, and each of the other two axes has at least √2 grid spacings on **at least one** side. Axis permutations and independent reflections are allowed. The minimum expansion of a centered cube is √2 on each face. If the grid can be repositioned, the tight side lengths up to permutation are `2+√2`, `2+√2`, and `2+2√2` times the grid spacing.

For 10 mm site spacing, an enclosure permitting one-sided travel can attain spans of approximately 34.1422 × 34.1422 × 48.2843 mm (rounded upward). A positioner with the grid centered needs at least 14.1422 mm beyond each outer grid plane when specifying clearance to four decimal places. These numbers concern the swept centerline. Equipment clearances for tool width, acceleration, backlash and obstacles require additional allowances.

Marco Ripà posed the original question and gave a 12-segment construction. Felix Graeber supplied both the unrestricted upper and lower bounds of eleven, including a checked Lean proof. The present finite computation concerns the bounding box of the scan. [Original question](https://math.stackexchange.com/questions/4848183) · [Graeber’s prior proof and statement correction](https://github.com/lefttosolve2/open-math-agents/pull/170460)

## An attaining layout

![Three projections and an oblique view of the eleven runs and the smallest containing box](clearance-envelope.svg)

Write `r = √2`. Consecutive entries in a row are the endpoints of one closed segment.

| Run | First endpoint | Second endpoint |
|---:|---|---|
|1|(0,0,0)|(0,2,2)|
|2|(1−r,0,1)|(2,0,1)|
|3|(−r,−r,2)|(2,2,2)|
|4|(0,1,0)|(2,1,2)|
|5|(0,1,2)|(2,1,0)|
|6|(0,2,0)|(2,0,0)|
|7|(0,2,1)|(2,2,1)|
|8|(1,0,0)|(1,0,2)|
|9|(1,2,1−r)|(1,2,2)|
|10|(2,0,2)|(2,2+r,−r)|
|11|(2,2+r,−r)|(−r,−r,2)|

The segment contact graph has the ten edges `(1,11) (2,8) (2,11) (3,11) (4,5) (4,11) (6,11) (7,9) (9,11) (10,11)`. Each contact is a single point, and the contact graph is a tree. The first ten segments contain all 27 sites. The eleventh is a connector. Its required extremes produce the box `[-r,2] × [-r,2+r] × [-r,2]`. Reflections and axis permutations give every permitted placement.

The [second enumeration](audit_partial_covers.py) reconstructs the support lines from integer coordinates and checks the missing-site counts using a different branching order. For the full ten-support case it finds 24,762 labeled families and the same 669 symmetry classes.

## Why every eleven-run layout needs the same allowances

Take any connected cover inside the box. A proper supporting line through at least two grid sites is determined by its pair of sites. There are exactly 253 such lines, 49 passing through three sites and 204 through two. A point segment can be discarded if it meets another segment, and multiple collinear segments may be replaced by their common convex hull inside the box. Graeber’s lower bound excludes a cover using ten or fewer pieces.

Choose an inclusion-minimal subset of these grid-determined supports which covers all sites contained in any grid-determined support of the proposed design. Denote its size by `m` and the number of sites outside its union by `u`. The other `11−m` segments can be treated as arbitrary connectors. A site outside this union must be covered by a different singleton connector for each such site, since a segment covering two such sites would itself be grid-determined. Hence `27−3m ≤ u ≤ 11−m` and `8 ≤ m ≤ 11`. A segment whose infinite support runs through a grid site beyond its endpoint causes no difficulty. Counting that site on its support only enlarges the set of arrangements considered by the lower bound.

The support graph joins two different lines whenever their infinite Euclidean lines meet. Each component of the selected support graph must be touched by a remaining connector whenever there is more than one component. This requirement holds even when arbitrary connectors touch one another.

| `m` | `u` | Exhaustive result |
|---:|---:|---|
|11|0|117,426,114 cover-search leaves, zero with connected supports.|
|10|1|822,792 leaves across four missing-site symmetry classes, zero possible common through-site connectors.|
|10|0|669 full-cover orbits, including coverage-redundant tenth supports. There are six possible support/attachment choices and twelve exact transversal solutions. Each has the stated clearance profile.|
|9|2|4,831 leaves across twenty missing-pair symmetry classes. No two through-site connectors can touch every component.|
|9|1|No nine-support cover of exactly 26 sites.|
|9|0|Four full-cover orbits. For each orbit, two arbitrary connector lines cannot touch all nine supports.|
|8|3|26 leaves across 101 missing-triple symmetry classes. No three through-site connectors can touch every component.|

The three counting and geometry checks below explain how to reproduce the table.

1. **Coverage.** Choose an uncovered site and branch on the first selected available line that contains it. In later sibling branches, exclude lines already considered at that site. With `n` uncovered sites and `k` remaining lines, a branch needs a gain of at least `n−3(k−1)` sites. It also needs at least `n−2k` lines adding three new sites apiece, whose newly added triples are disjoint. These necessary conditions prune the search. Every inclusion-minimal covering family is visited. Missing-site tuples are enumerated up to the 48 symmetries of the cube. Site-cover orbits are computed from the actual signed-permutation action on the 253 lines. The all-pair search considers every minimal cover of size eleven. Families having a smaller grid-determined backbone are covered by the remaining rows.
2. **Pinned and free connectors.** A prescribed uncovered site `p` and a target support determine a plane. A line through `p` meeting supports in two different planes must follow the intersection of those planes. If the targets all determine one plane, a generic direction within it meets every target line in the plane. The checker enumerates these incidence patterns and tests whether their union touches all components. For nine supports covering all 27 sites, the checker exhibits for each orbit three parallel supports in one plane `H`. The remaining six are mutually parallel, disjoint from `H` and noncoplanar. One of two proposed connectors must meet two of the first three lines, forcing it to lie in `H`. The other would have to meet all of the remaining six. Any family of parallel lines admitting a common transverse line is coplanar, so this is impossible.
3. **Unpinned transversal and required junctions.** For ten supports that cover the whole grid, every cover has at least six support components. Choose one target line in each component, enumerating their Cartesian product. For a target with direction `e` through `b`, a connector with direction `d` and moment `m = p × d` must satisfy `d·(b×e) + m·e = 0`. Gaussian elimination over the rationals gives the common kernel. Exclude directions at infinity and directions parallel to any of the selected targets. A connector serving different components cannot coincide with any target. Impose `d·m = 0`, including the projective point at infinity in the scalar parameter used for a two-dimensional kernel. Every surviving kernel has at most dimension two after these exclusions. In the twelve surviving solutions the exact coordinates lie in `ℚ(√2)`. Intersect each connector with every chosen target. A real layout with that attachment choice must include these junctions **inside the segments**, so every box containing it contains the complete bounding box of those junctions and the grid. Up to independently reflecting coordinates, all twelve boxes have two axes with one-sided overshoot √2 and one with two-sided overshoot √2.

## Replay

Run `python verify.py` with Python 3.10 or later, SymPy, and a C++20 compiler named `c++` (or set `CXX`). On Windows with Python and SymPy installed on Windows and the compiler installed in WSL, use `python verify.py --wsl`. The verifier builds its C++ helper in a temporary directory. It generates its incidence data from the 27 grid coordinates and verifies the explicit segment witness independently of the lower-bound search. Every geometric comparison uses integer, rational, or exact quadratic-algebraic arithmetic. This is an executable exhaustive certificate. The travel-clearance theorem has not been checked by Lean.
