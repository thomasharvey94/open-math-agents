# Five equal triangles cannot tile the unit cube, even with folding

In any exact tiling of the unit cube by five nondegenerate, finitely folded Euclidean triangles, **one of the triangles has all three corners at cube vertices**. Its planar area is a positive integer multiple of one half. In particular five equal-area triangles cannot tile the cube: each would have area $6/5$. This rules out even noncongruent triangles. Five congruent squares also cannot tile the cube, in any orientation. More generally, a convex sheet that does tile the cube in five congruent copies must be a quadrilateral, pentagon or hexagon.

These statements concern exact attainment in [Nandakumar's question](https://mathoverflow.net/questions/494950/to-cover-the-surface-of-a-cube-with-mutually-congruent-planar-convex-regions). Its sharp infimum is $6/5$, and five arbitrary congruent convex sheets might still attain it.

## Local geometry at equality

The companion [Lean proof](EqualityRigidity.lean) now establishes three properties of every minimum-area cover in the unrestricted model. The union of the actual folded images is exactly the cube surface, distinct sheet images overlap in a set of zero surface area, and every measurable subregion of any one sheet preserves its area under the fold. The last property applies to regions crossing crease lines. The angle and polygon arguments below use additional written geometry.

Use the finite-panel model in the proposed statement. Equality of total area and surface area makes the covering multiplicity exactly one almost everywhere on the surface and zero almost everywhere outside. One can first partition each sheet among its isometric panels measurably to see this from area preservation. The planar faces of the cube have their ordinary Euclidean metrics. Three right angles meet at each of its eight vertices, giving intrinsic angle $3\pi/2$; all other surface points have angle $2\pi$.

For completeness, the finite convex panel assumption also justifies the use of polygonal tilings for a sheet initially specified only as convex. Each full-dimensional panel map is the restriction of an affine isometric embedding of the plane, as follows by distances to three noncollinear points. The full-dimensional closed panels cover the sheet, by density of its interior and finiteness. The agreement set of two distinct affine maps is empty, a point or a line. Subdivide the source by all the agreement lines and an arbitrary line through each isolated agreement point. On each full-dimensional connected open cell the continuous sheet map uses just one affine formula: the finitely many distinct values there are locally separated. The closures of the cells are compact convex. Equality forces each image cell into a single closed cube face, since any point of its relative interior outside the surface gives wasted positive area, and two distinct face planes intersect in only a line. The resulting finitely many planar convex cells covering a square face have disjoint interiors.

Every such cell is a polygon. For each other cell choose a weak separating line for their disjoint open interiors. Intersect the associated closed halfplanes containing the first cell with the face square. The intersection equals the first cell: if it were larger, its interior outside the cell would contain an open set missing the interiors of all covering cells, which is impossible. Pulling these polygons back gives a finite polygonal subdivision of the sheet. The sheet is convex and is the convex hull of its finitely many subdivision vertices.

Subdivide along all image edges to obtain actual triangles on the cube surface. Their interior multiplicities are one. At any point, the incident source sectors therefore exactly partition the angle in the surface link, even when two boundary arcs of the same sheet meet there. A source interior point uses $2\pi$ and can only map to an ordinary surface point, where it uses the whole angle. At a source side-interior point the sector angle is $\pi$. A true polygon corner contributes its interior angle strictly between zero and $\pi$. Corner and side incidences are counted with multiplicity. This description omits artificial crease vertices and ordinary points where two straight sides pass each other.

The interior of each sheet develops isometrically across cube edges. Fix a chart by unfolding one of its face cells into the usual coordinate plane. In adjacent cells the unfolded cube face grids match: across a crease on a cube edge the next face is the reflected unit square, and in the interior of a face the continuation is the same plane isometry because overlap of interiors is excluded. Propagating across the connected interior gives **one square lattice in that sheet's source plane containing every preimage of a cube vertex**. This only asserts lattice membership; distinct points may develop to different lattice points over the same cube vertex.

## The five-triangle argument

The true triangle angles total $5\pi$. At each of the eight cube vertices at most one straight side sector fits, so true corners contribute at least $\pi/2$ there. At any ordinary point carrying a true corner at most one straight sector fits, so true corners there contribute at least $\pi$. Consequently there can be at most one ordinary point carrying a triangle corner.

Suppose every triangle has at least one corner away from the cube vertices. There must be exactly one such surface point $P$. The lower bounds above already sum to $5\pi$. Thus at each cube vertex true corners sum to exactly $\pi/2$, and at least five of the fifteen triangle corners map to $P$. There are at most ten corners left for the eight cube vertices. A cube vertex receiving exactly one true corner needs a right triangle angle. Five nondegenerate triangles have at most five right angles. At least three cube vertices must therefore receive at least two true corners each, requiring at least $8+3=11$ corners. This contradiction proves the assertion.

Three source corners lying in one square lattice give triangle area $|\det(v,w)|/2$ with $v,w\in\mathbb Z^2$. Such a triangle cannot have area $6/5$.

## Five squares

Each cube vertex needs at least one true sheet corner. Thus among five squares at least one square would have two corners mapping to cube vertices. Its squared side is $6/5$ and its squared diagonal is $12/5$. Neither is an integer, while the squared distance between two points of a unit square lattice is an integer. This also works for tilted squares and for folded sheets crossing multiple faces.

## At most six sides

Let a common convex sheet have $k$ true corners. On the intrinsic cube surface consider the graph of the sheet boundaries, suppressing ordinary degree-two points and retaining all eight cube vertices. This is a finite cellular graph on the sphere. Each sheet interior is an open disk mapped injectively by the angle and multiplicity argument above, so there are five faces. Loops, multiple edges or distinct boundary points of a single sheet that have the same image cause no change to the incidence count.

If there are $r$ ordinary vertices, Euler gives $E=11+r$. Each cone vertex has degree at least two, and every retained ordinary vertex has degree at least three. Therefore $16+3r\le2E=22+2r$, so $r\le6$. Every true corner contributes one incident sector; hence $5k\le 2E\le34$. It follows that $k\le6$. The preceding triangle result excludes $k=3$. The same computation for $n$ faces gives $nk\le6n+4$.

A further quick filter follows from $\sum_v(\deg v-2)=6$. At least two cube vertices have degree two. Their sectors either consist of a straight angle and a right angle, or are two true angles summing to $3\pi/2$. Thus the common polygon has a right angle or two angles (possibly the same angle on different copies) summing to $3\pi/2$. In particular regular pentagons and regular hexagons cannot be used either.

