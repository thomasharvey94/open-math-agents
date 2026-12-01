# A direct map from 4321-avoiding involutions to simultaneous cores

Tewodros Amdeberhan asked for this bijection on MathOverflow. Michael Schleppy and Stoyan Dimitrov gave direct bijections in 2026. This contribution supplies an explicit column formula and a Lean verification. It also uses the nonnesting involution encoding of Barnabei, Bonetti and Silimbani and the core-partition poset studied by Yang, Zhong and Zhou. [Question](https://mathoverflow.net/questions/257011) · [Schleppy and Dimitrov](https://doi.org/10.1007/s00026-026-00840-y) · [Restricted involutions and Motzkin paths](https://arxiv.org/abs/0812.0463) · [Core partition poset](https://arxiv.org/abs/1406.2583)

Let $n\ge1$ and draw an arc for each two-cycle of the involution. Let $h_j$ count arcs crossing the gap after position $j$, including the two outer gaps. The partition's set of first-column hook lengths is
$$B=\{j+(n+1)k:1\le j<n,\quad 0\le k<h_j\}.$$
If its elements in decreasing order are $b_1>\dots>b_\ell$, its row lengths are $b_i-\ell+i$.

For example, the involution $(1\;3)(2\;5)$ on five symbols fixes 4. Its gap heights are $0,1,2,1,1,0$. The set $B$ is $\{1,2,3,4,8\}$, giving the partition $(4,1,1,1,1)$. Its hook lengths are $1,2,3,4,8$, so it is simultaneously a 5-, 6- and 7-core.

## Why the inverse works

A nested pair of arcs gives a decreasing subsequence of length four. Without nestings the opening vertices, closing vertices and fixed points each have increasing images. A decreasing subsequence can use at most one from each of these classes. Consequently the allowed matchings have a simple inverse from the height path. Pair the first rise with the first fall, the second rise with the second fall, and so on, and fix each level step. The excess of rises over falls in every prefix guarantees each paired rise occurs first.

In the beta-set diagram a cell is a pair formed by an occupied position $b$ and an empty position $t<b$. Empty positions strictly between $t$ and $b$ count cells to its right; occupied ones count cells below. Its hook length is therefore $b-t$. Avoiding hook lengths $n,n+1,n+2$ says precisely that subtracting one of these integers from a bead, whenever the result is nonnegative, must land on another bead. Position zero is empty.

Subtraction of $n+1$ makes the beads in each residue class an initial segment. Classes $0$ and $n$ are empty: their bottom positions would be $0$ and $n$, both forbidden. In the remaining columns, subtraction of $n$ and $n+2$ imposes the two neighboring height inequalities $|h_{j+1}-h_j|\le1$. Conversely these inequalities guarantee all three subtraction rules. Counting the beads in each column recovers $h$, and matching the rises and falls recovers the original involution.

The reference implementation independently enumerates all involutions up to size 10, tests every four-term subsequence for avoidance, computes the ordinary hooks in the resulting Young diagrams and checks the output against a separate enumeration of all simultaneous-core beta sets. At size 10 it finds exactly 2,188 distinct outputs. See [check_bijection.py](check_bijection.py).
