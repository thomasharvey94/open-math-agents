# Exact classification for eight vertices

There are **26,165 realizable triangulation families** for eight cyclically labelled vertices and **1,748 up to dihedral relabelling**. Every family has an integer realization with no three vertices collinear, even when straight angles and nonadjacent collinear triples are permitted in the definition. Our archive supplies a realization of each orbit in a translate of [0,103]².

| Dihedral orbit size | 1 | 2 | 4 | 8 | 16 |
|---|---:|---:|---:|---:|---:|
| Number of orbits | 1 | 2 | 18 | 193 | 1,534 |

The encoding uses 20 bits. List all pairs (i,j), 0≤i<j<8, in lexicographic order, omitting boundary pairs. The corresponding bit is set exactly when the diagonal appears in at least one realized triangulation. This determines its family: an abstract triangulation occurs precisely when all its diagonals occur in the union. Indeed such diagonals individually lie in the polygon and have open segments in its interior. Two with noninterlacing endpoints cannot cross transversally by the separation property of a disk; coincident overlaps of distinct diagonals would put a boundary vertex inside a legal diagonal. The edges of the abstract triangulation therefore form a straight triangulation of the polygon. Equivalently, any abstract triangulation with a diagonal outside the union is absent.

## An order normalization for the exhaustive upper bound

Place an exposed vertex at (0,0), with all other points at strictly positive abscissas. Illumination directions from the origin can be represented by their slopes. Choose α strictly smaller than every such slope. For sufficiently small ε>0 apply the projectivity

    (x,y) ↦ ((y−αx)/(x+ε), −x/(x+ε)).

It fixes the origin and sends all other points to positive abscissas. Its homogeneous matrix has determinant ε>0. All vertex denominators, and the denominators on the convex hull, are positive. Consequently all triple orientations, between-relations and segments are preserved. For distinct slopes the limiting new abscissas y/x−α give the strict relative order. On a common ray of slope s the new abscissa (s−α)x/(x+ε) strictly increases with x. Thus after sorting the transformed points by abscissa, every triple (0,i,j) with 0<i<j has nonnegative orientation. This permits all ties in angular order and ensures distinct transformed abscissas. The labels used for this sweep are independent of cyclic polygon labels.

Enumerate ternary orientations of all 56 triples in this normalized order. Enforce the 70 four-point sign constraints proved in the [hexagon note](triangulation-families.md). There are **883,416** surviving tables. For each, consider all 5,040 cyclic vertex orders starting at the leftmost point. A proper boundary crossing or a third vertex on a boundary edge excludes that order. A counterclockwise simple polygon makes a strictly positive turn at the uniquely leftmost point. These tests leave **84,102,525** pairs of tables and orders. For each pair test the 132 abstract triangulations by the signed-area criterion in the [original note](triangulation-families.md). Form the union of diagonals and include all rotations and reversals of the labels. The union of outputs has 26,165 masks. Nonrealizable candidate tables can only enlarge the upper bound.

## Independent lower bound

[The coordinates](graphs-witnesses-8.txt) give a mask followed by eight cyclically ordered integer pairs for each of 1,748 representatives. The [independent verifier](verify-octagon.py) checks simplicity, positive area, absence of collinear triples, all 132 triangulations, and equality between the stored mask and their union of diagonals. It checks for every abstract triangulation that containment in this mask gives exactly the actual face tests. Applying all 16 label symmetries and comparing with the exhaustive upper list gives equality. Pseudorandom search discovered the witnesses; their validity is tested deterministically from the published coordinates.

Reproduce from this directory with Python 3 and a C++20 compiler:

    python octagon-data.py 8
    c++ -O3 -std=c++20 octagon.cpp -o enumerate
    ./enumerate graphs-input-8.txt graphs-upper-8.txt
    python verify-octagon.py

The verifier imports the adjacent [heptagon verifier](verify-seven.py). Running the upper algorithm on six and seven vertices gives 134 and 1,618, in agreement with the two earlier classifications obtained without projective normalization. Related results and references appear in the [general recognition note](triangulation-families.md).
