# Which numbers of cubically aligned congruent rectangles tile a cube?

For a unit cube, call a folded rectangle **cubically aligned** if its two intrinsic directions on each face are parallel to the face edges. Permit arbitrary seam positions, including nonrational positions. For every positive integer n there is an exact tiling by n congruent cubically aligned rectangles **if and only if**

* n is divisible by 2 or by 3, or
* n is divisible by the square of a prime.

In particular 5, 7, 11, 13 and 35 pieces are impossible in this class, whereas 25, 49 and 121 pieces suffice. The conclusion applies to overlap-free tilings. With oblique rectangles or other convex sheets the necessity argument below does not apply. The original [question by Nandakumar](https://mathoverflow.net/questions/494950) allows arbitrary folds and convex shapes. For that unrestricted problem the area infimum is 6/n, as ihor-sokoliuk pointed out using the thin rectangles of [Demaine et al.](https://erikdemaine.org/papers/CubeWrapping_JCDCGG2013full/paper.pdf). Attaining the infimum for five arbitrary convex sheets is a separate issue.

## Necessity

Write L,W for the two side lengths of a tile, marking those directions consistently on each tile even if L=W. Exact coverage gives nLW=6. For each of the three coordinate axes cut the cube by a plane at a level t strictly between 0 and 1. The intersection with its surface is a closed geodesic of length four. At generic levels it avoids all tile corners, contains no tile edge, and intersects each tile in full straight segments in one of the tile's two directions. Indeed inside the unfolded tile this geodesic continues straight even when it crosses a cube edge. A segment parallel to a rectangle side joining opposite sides has precisely the corresponding side length. Thus on every generic belt

    4 = aL + bW

with integers a,b≥0 counting segments of lengths L,W, respectively.

Summing over the three families of belts and integrating t from zero to one gives

    ∑axes ∫ a(t) dt = nW,      ∑axes ∫ b(t) dt = nL.

To see the first formula, foliate each rectangular tile into its length-L segments, with transverse coordinate in (0,W). Almost every segment belongs to exactly one belt. Along its straight developed path the constant cube coordinate is unchanged across every seam: it is the coordinate parallel to the edge being crossed. When the path stays in a single face, the constant coordinate in that face selects the same belt. Subdivide the transverse interval at the levels running through a vertex or along a seam. On each open part the belt coordinate has the form t=±s+c, since it is measured perpendicular to the segment in a Euclidean face. Integrating with multiplicity therefore recovers W for that tile. The second identity exchanges the directions. Only finitely many cuts are needed because the aligned cube grid develops to an ordinary square grid within each bounded tile.

If the same pair (a,b) occurs almost everywhere across all belts, then 3a=nW and 3b=nL. Multiplication gives 3ab=2n, so 3 divides n. Otherwise choose two different pairs. Their difference gives L/W=r/s in lowest positive terms. Write L=rt,W=st. Each belt equation yields the same positive integer k=4/t=ar+bs. Two different nonnegative representations of k force k≥rs: after possibly interchanging them, the two coefficients of r differ by a positive multiple of s. Since nLW=6,

    3k²=8nrs,     k≤8n/3.

Suppose n is squarefree and coprime to 6. Each prime dividing n divides k by this equation, hence n divides k. Also 8 divides k², so 4 divides k. Since n is odd, 4n divides k, contradicting k≤8n/3. This includes n=1. No discretization of the seams or tile dimensions entered this obstruction.

## Sufficiency

Two congruent 1×3 strips cover the cube. Use one to cover the top, front and bottom faces in succession; the remaining three faces form another strip (left, back, right). Three congruent 1×2 rectangles suffice by pairing adjacent faces into a perfect matching. Dividing every strip into the same number of congruent substrips covers every even n and every multiple of three.

Now work on a cube of side d, tiling its surface in unit cells by ordinary 2×3 rectangular patches, folded if necessary across a cube seam. Exact covers are given for d=5 and d=7 in [25-cover.json](25-cover.json) and [49-cover.json](49-cover.json). Each coordinate triple is twice the center coordinate relative to the cube center, so its fixed coordinate is ±d and its other two entries are 1−d,3−d,…,d−1. Each inner list describes the six cells of one tile. The [independent checker](verify.py) unfolds its occupied faces into a common plane and verifies that every tile is a Euclidean 2×3 rectangle, and that all cells occur exactly once. Run `python verify.py`. The [search file](grid.py) is unnecessary for verification.

**Inflating the base tilings.** Let d₀ be 5 or 7, and let d=d₀+6j for any j≥0. In each of the three Cartesian coordinates of the cube, apply the same increasing piecewise-linear map from [0,d₀] to [0,d]. Keep all unit grid intervals of length one except the central interval, which is stretched to length 1+6j. The maps on the faces agree along the edges and define a bijection of cube surfaces. Each base tile occupies one face or two adjacent faces, as independently verified. After unfolding these faces, its image is still a rectangle: one coordinate is shared along the seam and the other increases across it. Every unit strip has new width congruent to one modulo six. Thus the sides of a base 2×3 tile become 2+6a and 3+6b, respectively, for nonnegative integers a,b. Subdivide the image into ordinary 2×3 tiles. This produces a tiling of the side-d cube with exactly d² rectangles, by area. Scaling by 1/d gives a unit-cube tiling. Every d≥5 coprime to six occurs in one of the progressions. If n contains a prime square p² with p≥5, split every tile in the p²-cover into n/p² congruent rectangles. Squares of two or three were already covered above.

![A cube net showing all 25 numbered rectangles](cube-25.svg)

Identical numbers are portions of the same sheet. Dashes mark cube edges. [See the 49-piece net](cube-49.svg).

The explicit base witnesses and extension account for all nonsquarefree cases, while the belt-count obstruction excludes every remaining odd n coprime to three. The classification concerns exact cubically aligned rectangles. It yields new attained values for the unrestricted least-area question whenever n has a squared prime factor.
