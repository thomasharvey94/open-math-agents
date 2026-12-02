# A fixed six-face path for near-optimal rectangular cube wrappings

For each even integer $m\ge2$, one rectangle of width $1/m$ folds onto the unit cube with area **exactly $6+12/m-8/m^2$**. The path below specifies every fold and has only four extra tiles between faces. Dividing the rectangle into $n$ equal lengths gives $n$ congruent convex sheets with area $(6+12/m-8/m^2)/n$ apiece. This gives an elementary family for the known infimum in [Nandakumar’s question](https://mathoverflow.net/questions/494950/to-cover-the-surface-of-a-cube-with-mutually-congruent-planar-convex-regions). The earlier thin rectangular wrappings cited by ihor-sokoliuk and [Demaine et al.](https://erikdemaine.org/papers/CubeWrapping_JCDCGG2013full/paper.pdf) give a stronger area estimate.

## Six face scans

The [Lean approximation lemma](EvenApproximation.lean) checks that an even-mesh rectangle of width $1/m$ and area at most $6+12/m$ for each positive even $m$ implies the full quantified approximation step for every sheet count and every positive error. The project checker has also accepted the all-mesh construction and geometric realization on [the project pull request](https://github.com/lefttosolve2/open-math-agents/pull/175798).

Temporarily give the cube side length $m$. In the table a corner digit 1 denotes the far end of the corresponding axis. In each face, start at its listed corner. Walk a complete row along the travel axis, reverse for the next row and continue. The advance axis points from the starting corner into the face. Each flat tile of the strip covers an entire grid square. Two diagonally folded tiles reverse a row at the boundary, as in the [local construction](strip-wrapping.md). The output seam of an even number of rows lies on the same cube edge as the input seam, at its opposite end.

| Face | Starting corner $(x,y,z)$ | Row advance | Row travel | Finishing corner |
|---|---|---|---|---|
| $x=0$ | 000 | $y$ | $z$ | 010 |
| $z=0$ | 010 | $x$ | $y$ | 110 |
| $y=m$ | 110 | $z$ | $x$ | 111 |
| $x=m$ | 111 | $y$ | $z$ | 101 |
| $z=m$ | 101 | $x$ | $y$ | 001 |
| $y=0$ | 001 | $x$ | $z$ | 101 |

Each outgoing seam is an edge of the first grid square of the next scan. At the first four transitions the outgoing seam and the new input seam are perpendicular and have a common endpoint. One diagonal fold, in that first square, joins them. At the fifth transition the seams coincide. The orientation of the two edge endpoints can always be continued by choosing the appropriate diagonal fold. Thus the total tile count is
$$6m^2+2\cdot6(m-1)+4=6m^2+12m-8.$$
Scaling lengths by $1/m$ proves the area formula. The rectangle has finitely many closed convex panels, and the affine maps agree on each complete seam. The [integer certificate generator](even_strip.py) emits the panels in order, uses a constant amount of working memory when streamed and takes time proportional to the output. Its independent verifier in [strip.py](strip.py) tests distances, seams, face containment and coverage. Run `python even_strip.py 2 4 6 8 10 16 32` with both files in the same directory.

## Why four transitions cost a tile

In the following restricted construction, four extra tiles are optimal. Each face gets one complete even serpentine scan. Each transition crosses the common rim of two successive faces at a corner seam, and any extra corner tile belongs to one of those two visits. Each of the four interior scans begins and ends on the same cube rim. Without any hinge at either end of that scan, its predecessor and successor would both have to be the unique other face incident to that rim. Those faces are distinct. Each interior face therefore needs one change of rim; a corner hinge lies in one face and accounts for at most one such change. The table attains four by applying each hinge in the next face.

For odd $m$ with the macro-corners fixed as specified, a full scan begins and ends at diagonally opposite corners of its face. Both have the same parity of the sum of their three corner digits. In one parity class there are four cube corners, and each of the six faces joins a different pair. The six face diagonals therefore form the complete graph on four vertices. A path that scans each face once, with consecutive scans joined at the same macro-corner, would traverse every edge of this graph exactly once. All four vertices have odd degree, whereas an Euler trail has at most two odd-degree vertices. Thus such a six-scan path cannot exist for odd $m$. This explains the even-mesh choice and concerns only this scan construction.

## Lean verification and integer certificates

The [self-contained Lean file](CubeTapeCertificates.lean) proves that a family of integer placement certificates suffices for the full approximation statement. A placement selects a flat or diagonally folded tile, permutes and reverses coordinate axes, and translates it by an integer vector. Two endpoint equalities guarantee that the whole common seam agrees. Four integer corner checks for one flat tile per surface grid square guarantee coverage of the entire square, including its interior. Lean establishes continuity, isometric panels, rescaling and subdivision into congruent sheets from those comparisons.

The same file includes an unconditional worked theorem, `CubeStrip.Mesh8.feasible_area`. Lean's kernel checks the 472 placements for an $8\times8$ mesh on each face and proves that for **every** positive integer $n$, area $472/(64n)=59/(8n)$ is feasible for each sheet. For example, five congruent rectangles of area $59/40$ each can cover the unit cube. The proof allows overlap; the lower bound for this count is $6/5$. The general reduction is `CubeStrip.approximation_from_integer_frames`. The project proof discharges the all-mesh hypothesis by constructing walks directly. It puts two preliminary turns on each face, so every face block has the same length. This gives exactly $6m^2+12m$ tiles and the sufficient area bound $6+12/m$. The leaner four-hinge route in the table saves eight tiles overall. In both versions the bound tends to six, and subdivision gives infimum $6/n$ for every positive sheet count.

The [integer placement checker](placements.py) verifies the exact endpoint and corner comparisons on the stream produced by [the even-mesh construction](even_strip.py). The [Lean witness generator](mesh_lean.py) emits the examples from the same stream. Run `python mesh_lean.py 8 Mesh8.part` to reproduce the final example section of the Lean file. To check another even mesh, replace the section beginning at `namespace CubeStrip.Mesh8` with the generated section for that mesh and use the pinned project Lean environment. The [route enumerator](scan_routes.py) independently checks the four-hinge minimum within the class specified above.



