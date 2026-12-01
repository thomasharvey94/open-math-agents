# Which triangulation families occur in a hexagon?

For six cyclically labelled vertices there are exactly **134 realizable families**, in **21 classes** under rotations and reversals of the labels. Every class has a representative with integer coordinates in a translate of the square [0,6]². Straight angles are allowed. A second result below gives a polynomial-size existential real system for recognizing an explicitly listed family on an arbitrary number of vertices.

The question is [Matt Brin’s MathOverflow problem](https://mathoverflow.net/questions/119023). On the Left to Solve board, davidNbreslauer gave the orientation criterion via [Yaron Lipman, *Bijective mappings of meshes with boundary and the degree in mesh processing*](https://doi.org/10.1137/130939754), an existential decision procedure enumerating all triangulations, and the pentagon case. We use that criterion. For a simple counterclockwise boundary, an abstract triangulation is realized exactly when every face in cyclic vertex order has positive signed area. Indeed the boundary map is a homeomorphism and the affine map on every positively oriented triangle preserves orientation. Lipman's bijectivity theorem then applies.

## Hexagon enumeration

Number the 14 triangulations by splitting the interval [0,5] at its root triangle (0,k,5) in increasing k, then recursively enumerating the left and right intervals, left index outermost. Bit i of a decimal family mask denotes triangulation i. The least mask in each dihedral orbit and the number of labelled families in that orbit are:

| Least mask | Orbit size | Least mask | Orbit size | Least mask | Orbit size |
|---:|---:|---:|---:|---:|---:|
|1|6|2|6|3|12|
|4|2|5|6|7|12|
|10|3|11|12|21|6|
|31|6|53|12|90|6|
|99|3|103|6|107|6|
|127|12|149|2|159|6|
|363|3|511|6|16383|1|

**Upper bound.** Apply a shear (or rotate the axes) to make all six abscissas distinct. Consider four points a,b,c,d in increasing abscissa order. The signs of the four ordered triples abc, abd, acd, bcd form a monotone sequence in one of the two directions, with at most one zero unless all four vanish. To see this, let u,v,w be the three adjacent slopes, A=v−u, B=w−v. The four signs are those of A, A+λB, μA+B, B, where λ and μ are respectively the last horizontal gap divided by the sum of the last two and the first horizontal gap divided by the sum of the first two. Both lie strictly between zero and one. For opposite endpoint signs the middle expressions change sign in the asserted order since λμ<1. Two vanishing determinants among four triples imply four collinear points.

There are 20 triples and 15 four-subsets. Enumerate the ternary tables in lexicographic triple order, dropping a prefix whenever its entries on a four-subset cannot extend to one of the 17 permitted patterns. This leaves 5,161 tables. For each, enumerate the 120 cyclic vertex orders starting at the leftmost vertex. Discard any boundary with properly crossing edges, or a boundary edge with a third collinear vertex strictly between its endpoints (the abscissas decide betweenness). For each remaining case, read the positively oriented triples along its cyclic ordering and retain the triangulations whose four faces all have positive sign. Discard the empty family; every simple polygon admits a triangulation. Restore the labels by cyclic relabelling, optionally also by reversal and reflection. The resulting union contains precisely the 134 masks above and their specified translates within the orbits. Enumeration permits nonrealizable sign tables, which can only enlarge this upper bound. The complete branching and tests are in [sweep.py](sweep.py).

**Lower bound.** For every surviving mask, [hex-witnesses.json](hex-witnesses.json) contains all six coordinates in boundary order. Check closed-segment intersections for nonadjacent sides and exclude backtracking at adjacent sides. Evaluate the 20 integer determinants and the face test on all 14 triangulations. The resulting mask equals the dictionary key in all 134 cases. The determinant and boundary predicates are in [hex.py](hex.py). Each coordinate list is a translate of one in [0,6]². Run `python verify.py` in this directory for the witness checks and the independent exhaustive upper bound. All arithmetic used to classify polygons is exact.

## A polynomial-size test for any number of vertices

Suppose the input consists of n≥3 and an explicit duplicate-free list F of abstract triangulations, each presented by its n−2 triangular faces. Introduce real coordinates for n boundary vertices. Require distinct vertices, a simple closed boundary and positive signed area. Segment intersection and adjacent backtracking tests use a constant number of polynomial sign conditions per pair of sides. Include the signs of oriented triples (i,k,j), i<k<j, as bits bᵢₖⱼ. Each bit has a constant-size exact definition: either it is one and the determinant is positive, or it is zero and the determinant is nonpositive.

Use auxiliary real numbers Cᵢⱼ for intervals with i<j. Set Cᵢ,ᵢ₊₁=1 and, for j≥i+2, impose

    Cᵢⱼ = Σᵢ<ₖ<ⱼ Cᵢₖ Cₖⱼ bᵢₖⱼ.

The interval recurrence uniquely determines the numbers. It counts abstract triangulations with positive orientation on every face, since the root face (i,k,j) and its two child triangulations determine the triangulation uniquely. This counts the orientation predicate on subintervals, so no additional geometric assumption about the subinterval boundary is needed. Require positive face signs for every input triangulation and C₀,ₙ₋₁=|F|. The listed triangulations all occur, and the count certifies exhaustiveness. Conversely a realizing polygon supplies a solution to the system, after reflection if needed for counterclockwise orientation.

This is a characterization by an existential formula over the reals with O(n³+n|F|) arithmetic and sign tests. Indices and |F| contribute only polynomial bit length. It avoids enumerating absent triangulations even when a convex n-gon has Catalan-many. This gives an upper complexity bound. Whether a purely combinatorial, efficient recognition algorithm exists for all n is a separate question.
