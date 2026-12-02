# Five congruent parallelograms cannot tile a unit cube, even at a tilt

Suppose five congruent convex planar sheets fold onto the cube in finitely many isometric panels and attain its surface area without overlap. None can be a parallelogram. In particular **five tilted rectangles, just as five axis-parallel rectangles, cannot achieve area $6/5$ per sheet**. This is a necessary condition for [Nandakumar's problem](https://mathoverflow.net/questions/494950/to-cover-the-surface-of-a-cube-with-mutually-congruent-planar-convex-regions). It leaves open other convex quadrilaterals, pentagons and hexagons.

We use the equality-case geometry established in [the companion note](five-obstructions.md). In particular the interiors of the sheets embed in the intrinsic surface; every ordinary point has angle $2\pi$ and every cube vertex has angle $3\pi/2$. Each sheet develops in the square grid, with its preimages of the cube vertices precisely the points of its own developed unit lattice that belong to the sheet. The converse inclusion here follows by approaching a source lattice point through an incident developed cube-face cell: lattice points in a closed unit face square are its four vertices.

## Oblique parallelograms and general quadrilaterals

Every cube vertex needs a true sheet corner. If it receives only one, that angle must be $\pi/2$, since the other sector is straight. Any sheet with all its true corners at cube vertices has half-integral area by the lattice shoelace formula. A quadrilateral of area $6/5$ can therefore supply at most three true corner incidences at cube vertices. If no quadrilateral has a right angle, eight vertices require at least sixteen such incidences, while five sheets supply at most fifteen. Thus **a common quadrilateral would have to contain a right angle**. A parallelogram with a right angle is a rectangle.

## A rationality lemma for rectangles

In any exact finite tiling of the cube by congruent rectangles of lengths $L,W$, the ratio $L/W$ is rational, even if the rectangles are tilted and their edges form T-junctions.

In an oriented development of the surface, a rectangle determines an unordered pair of perpendicular line directions. Across any shared edge segment away from a cube vertex, both rectangles have this same pair. Paths transverse to the finitely many seams propagate the pair across the surface. Developing through a cube edge preserves the cube grid up to a translation and a quarter turn, and going around a cube vertex adds a quarter turn. Hence the angle between the two crosses, rectangle and cube, is globally fixed modulo $\pi/2$ in oriented charts. Choose the rectangle directions as coordinate axes. In those coordinates a cube face has positively oriented side vectors $(c,s),(-s,c)$ up to a quarter turn, where $c^2+s^2=1$.

For any $\mathbb Q$-linear map $f:\mathbb R\to\mathbb R$ define the signed area of a *marked* polygonal boundary by the usual determinant shoelace formula after applying $f$ to both coordinates of every marked vertex. This expression is invariant under translation and orientation-preserving quarter turns. Cutting a marked polygon into pieces leaves its signed sum unchanged provided the two copies of each new edge carry matching subdivisions. Inserting a mark in a horizontal or vertical edge has zero correction. For an oblique edge the correction need not vanish, but it changes sign upon reversing the edge and is invariant under chart transitions.

Superimpose the rectangle and cube face subdivisions, marking every intersection and endpoint on both sides. On summing over rectangles the added boundary marks have zero corrections. On summing over the cube faces the corrections along two copies of each subdivided cube edge cancel. The same common refinement can therefore be evaluated in the two ways. For $n$ rectangles this gives
\[
 n f(L) f(W)=6\big(f(c)^2+f(s)^2\big).
\]
If $L,W$ were independent over $\mathbb Q$, take $f(L)=1$ and $f(W)=-1$ on their span and extend linearly. It suffices to extend on the finite-dimensional span of the coordinates in the refinement, together with $L,W,c,s$; no regularity condition on $f$ is used. The right side is nonnegative and the left side is negative. This proves the lemma. For five rectangles $LW=6/5$, so $L^2,W^2$ are positive rationals.

## The possible pair of cube corners

Five rectangles supply true corners to at least eight cube vertices, so some rectangle has at least two true corners at cube vertices. In the developed plane their difference is a nonzero integer vector. Its squared length must be one of $L^2,W^2,L^2+W^2$. At most one of these three numbers can be an integer: two imply that both individual squares are integers, contradicting $L^2W^2=36/25$. If $L=W$, neither $L^2=6/5$ nor $2L^2=12/5$ is an integer, so assume the lengths are different. No rectangle can have three true corners at cube vertices.

If the pair is opposite, its integer diagonal vector is primitive, since any intermediate lattice point on the open diagonal would be a cube vertex in the sheet interior. Put $k=L^2+W^2$. The rational number $h=5|L^2-W^2|$ satisfies $h^2=25k^2-144$ and is therefore an integer. Factoring $(5k-h)(5k+h)=144$ and checking the positive factor pairs gives $k=3$ or $4$. An integer vector has squared norm different from $3$ modulo $4$, and every integer vector of squared norm $4$ is twice a unit vector. Neither value is the squared norm of a primitive lattice vector.

Thus the pair consists of the endpoints of a side. In cube-grid coordinates, write that side vector as $A=g v$, where $g\ge1$ is an integer and $v$ is a primitive integer vector. Every tile has its corresponding side in this direction or a quarter turn of it, of the same length. Any tile with a true corner at a cube vertex therefore has a second such corner. At most two per tile are possible. At least $d\ge4$ of the five tiles have such a side with lattice endpoints.

## Counting strips on the unit torus

Use oriented cube-grid charts and the torus $\mathbb R^2/\mathbb Z^2$. For any piece take the multiset of its four quarter-turned images modulo the unit lattice, counting multiplicities. On overlaps an integer translation has no effect and a quarter turn permutes the four images. Each whole cube face contributes four copies of the uniform unit torus. Hence the five developed rectangles, each taken with its four rotations, have total covering multiplicity $24$ almost everywhere. This can equivalently be seen by integrating any test function against the four developments and partitioning into the same face cells.

Two rotations of each tile have side parallel to $v$ and two perpendicular. A rectangle with side vector $g v$ projects onto the torus with multiplicity $g$ times a periodic interval count in the transverse coordinate $u=\det(v,x)\pmod1$. The interval length is
\[
 \alpha=|\det(v,B)|=\frac{6}{5g},
\]
where $B$ is the other side vector. Indeed, choose an integer vector completing primitive $v$ to a lattice basis. In these coordinates every cross-section between the two parallel sides has length $g$ periods in the direction of $v$. For $\alpha>1$ use the sum over lifts of the interval, so that complete turns are counted. The perpendicular group depends only on $u'=\det(Rv,x)\pmod1$, where $R$ is a quarter turn. The map $x\mapsto(u,u')$ is a surjective torus homomorphism of nonzero determinant and preserves normalized Haar measure. Consequently the two transverse coordinates are independent and uniform. Since the sum of a function of $u$ and a function of $u'$ is constant almost everywhere, each function is constant almost everywhere.

Removing the common factor $g$, the ten intervals in the parallel group must therefore have constant count $10\alpha=12/g$ almost everywhere. Each of the $d$ tiles with a side at lattice endpoints contributes the opposite pair of intervals $[0,\alpha]$ and $[-\alpha,0]$ modulo one: its two parallel copies differ by a half turn. Endpoints can be discarded throughout.

* For $g\ge4$, just to one side of zero these pairs supply at least $d\ge4$, greater than $12/g$.
* For $g=3$, near $1/2$ these pairs supply zero, so the total is at most $2(5-d)\le2$, below the required $4$.
* For $g=2$, near $1/2$ each such pair supplies two, so the total is at least $2d\ge8$, above $6$.
* For $g=1$ each interval has one complete turn plus a remainder of length $1/5$. After removing ten complete turns, the count must be $2$. Just to the right of zero the marked pairs supply at least $d\ge4$ remainder intervals.

All possibilities contradict constant coverage. This excludes rectangles at arbitrary orientations and completes the parallelogram obstruction.

The shoelace argument is an elementary dissection calculation related to the invariant of Kenyon and Smillie for translation surfaces. The cube-development background also appears in [Fuchs, *Geodesics on Regular Polyhedra with Endpoints at the Vertices*](https://amj.math.stonybrook.edu/html-articles/Files-2015-2024/16-40/). The argument here includes the edge-refinement and torus multiplicity steps because the tilings may have T-junctions and self-adjacent boundaries.

