# An elementary, reproducible thin-strip wrapping of the unit cube

For every positive integer $m$, one rectangle of width $1/m$ covers the unit cube by a continuous fold with finitely many isometric triangular panels. Its area lies between $6$ and $6+32/m$. Cutting its length into $n$ equal parts gives $n$ congruent convex sheets of area at most $(6+32/m)/n$ for every positive integer $n$. All of the folded material lies on the surface. This proves the approximation step H2 of the proposed reduction, including its continuity and convex-panel requirements.

This presents a construction for checking specific wrappings or formalizing the approximation argument. The sharp infimum is known. On the project board ihor-sokoliuk already derived it from the thinner rectangular wrappings of Akiyama, Ooya and Segawa quoted in [Demaine et al., Lower Bound 3](https://erikdemaine.org/papers/CubeWrapping_JCDCGG2013full/paper.pdf). Their area estimate has a better error term. The question about attaining area $6/5$ with five general congruent convex sheets remains separate.

## Building the strip

Temporarily work on a cube of side $m$. Tile each face by unit squares. A seam is one of the grid edges, with its endpoints ordered as the images of the bottom and top of the strip. One step adds one unit square to the source strip. Within a surface grid square the seam can move to any distinct edge:

* To reach the opposite edge, map the source square isometrically onto the entire grid square.
* To reach an adjacent edge, reflect one half of the source square across a diagonal onto the other half. For a coordinate check, write the input vertices as $A,D$ (bottom, top) and the output vertices as $B,C$ (bottom, top). If the common surface endpoint is the image of $A$, give $C$ that same image and fold along $BD$. The other two surface endpoints receive $B,D$. Each triangle has sides $1,1,\sqrt2$. If the common endpoint is the image of $D$, interchange top and bottom. These choices work for either input ordering.

Both constructions agree with the preceding tile along the full input seam since the restrictions to it are affine with identical ordered endpoints.

Visit the faces in order $x=0,y=0,z=0,x=m,y=m,z=m$. On each face scan the rows alternately forward and backward with $m$ full-square steps per row. The terminal seam in one row and initial seam in the next are successive collinear boundary edges. A single perpendicular grid edge directed inward at their shared endpoint joins them in two adjacent-edge folds. This uses $6m^2$ full tiles and at most $12(m-1)$ tiles for row changes.

Two consecutive faces share a rim. Choose one unit edge on that rim. On either face a grid square at the current seam and a grid square at the chosen rim edge can be joined by a chain of at most $2(m-1)+1$ grid squares, by moving one coordinate and then the other. In each square take the step between its entry and exit edges, skipping repeated edges. Linking the two faces thus costs at most $4m-2$ tiles per transfer. The total is at most $6m^2+32m$. A shortest path in the finite edge graph, as used by the accompanying implementation, costs no more than these exhibited routes.

The resulting source is $[0,T]\times[0,1]$, where $T$ is the number of tiles. It is folded continuously by the finite closed-set pasting lemma. Every surface square is represented by a flat tile during its row scan. Divide all coordinates by $m$. Cut the scaled source rectangle into $n$ congruent shorter rectangles by straight lines perpendicular to its length. Intersect the finitely many panels with each rectangle and translate the source coordinates for each copy. The pieces remain closed and convex, each map stays isometric on its panels, and the images cover the surface. For any positive error $\varepsilon$, choosing $m>32/(n\varepsilon)$ makes each sheet's area less than $6/n+\varepsilon$.

## Checking a concrete wrapping

Run `python strip.py 1 2 3 4 5 7 10 16` with ordinary Python. The generator constructs the ordered triangle images in integer coordinates. Its verifier checks exact squared distances on every panel, exact agreement along seams, containment in actual surface squares, full-square coverage of all six faces, and the area bound. For instance the mesh of size 16 gives 1,843 source squares of scaled area $1/256$ each. The argument above applies to every positive mesh size.

