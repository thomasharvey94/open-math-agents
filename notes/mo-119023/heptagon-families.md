# All 1,618 triangulation families of the labelled heptagon

A simple polygon with seven cyclically labelled vertices can realize exactly **1,618 different families** of straight triangulations without new vertices. Up to the dihedral group there are **135 classes**. One orbit has size one, 37 have size seven and 97 have size fourteen. Allowing collinear vertices adds no families for seven vertices: all 1,618 have integer-coordinate witnesses with no three points collinear.

Use the [determinant criterion and four-point sign argument for the hexagon](triangulation-families.md). With seven points there are 35 triples, 35 four-point constraints, 720 cyclic orders with the leftmost vertex first, and 42 abstract triangulations. Enumerating all necessary ternary sign tables gives 273,451 possibilities. Reject boundary crossings and collinear vertices on boundary edges. Test all 42 triangulations by the orientations of their five faces. This leaves 1,214 families with the starting label restricted to the leftmost vertex. Restoring the labels gives the upper bound 1,618. No assumption that every surviving sign table has a planar realization enters this bound.

For the matching lower bound, [generic-7.txt](generic-7.txt) gives all 1,618 integer-coordinate witnesses. Each row gives a decimal family mask, then seven coordinate pairs in cyclic label order. For every row the independent [verifier](verify-seven.py) checks positive signed area, simplicity including collinear contacts, all 35 triple determinants, and all 42 triangulations. It verifies equality of the upper and lower lists and computes the orbit count.

Reproduce the enumeration in a directory containing this note's files:

    python seven-data.py 7
    c++ -O3 -std=c++17 seven.cpp -o enumerate
    ./enumerate tables-7.txt upper-7.txt
    python verify-seven.py

Masks use the same root-split ordering as the hexagon note. No random assumption is used. A witness list suffices to reproduce the entire lower bound. The same C++ search at n=6 reproduces the independent Python count 134. Related work on polygon visibility recognition includes [Ghosh's necessary combinatorial conditions](https://cs.rkmvu.ac.in/~sghosh/visgraph2.pdf). The original question is [MathOverflow 119023](https://mathoverflow.net/questions/119023).
