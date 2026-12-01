# Independent sets in simultaneous left-right matrix compression

An exact polynomial-time algorithm for the decision problem would imply $\mathrm P=\mathrm{NP}$. This already holds for matrices with entries in $\{0,1\}$ and for two independently chosen complex matrices $X,Y$. The target dimension $r$ is part of the input. The question is by Ben, licensed under CC BY-SA 4.0. [MathOverflow question](https://mathoverflow.net/questions/486106) · [License](https://creativecommons.org/licenses/by-sa/4.0/)

Given a simple graph $G$ on $n$ vertices and an integer $2\le r\le n$, form the family consisting of $I_n$ and $E_{ij}$ for both orientations of each edge $\{i,j\}$. Every member is nonzero. We show that the two compression conditions in the source hold if and only if $G$ contains an independent set of size $r$.

**From an independent set to matrices.** Let $S$ be an independent set of size $r$ and take $X=Y$ to be the matrix whose rows are the coordinate row vectors indexed by $S$. The identity then compresses to $I_r$. For each edge, at least one of its endpoints is outside $S$, so its matrix unit compresses to zero.

**From matrices to an independent set.** Suppose $X,Y$ satisfy the source conditions. Write $x_i,y_i$ for the $i$th columns of $X,Y$. Each edge matrix compresses to $x_i y_j^T$, of rank at most one. A nonzero scalar multiple of $I_r$ has rank $r\ge2$. Thus every edge compression vanishes. Only the input $I_n$ can meet the second condition, which gives $XY^T=I_r$.

Let $B=\{i:x_i\ne0\text{ and }y_i\ne0\}$. Then

$$
I_r = XY^T = \sum_{i\in B} x_i y_i^T .
$$

Each term has rank at most one, so $|B|\ge r$. If $i,j\in B$ were adjacent, the two nonzero columns $x_i,y_j$ would give $x_i y_j^T\ne0$. This contradicts the zero edge compression. Any $r$ vertices in $B$ therefore form an independent set. This argument uses ordinary transpose, and it applies even when the entries of the two witnesses are unrelated complex numbers.

**Complexity.** There are $1+2|E(G)|$ matrices, each with $n^2$ one-bit entries, so even writing them densely takes polynomial time. INDEPENDENT SET is NP-complete by complementing the graph in Karp's CLIQUE problem. Input sizes $r<2$ or $r>n$ can be decided directly. The graph-encoded decision problem is itself in NP because a set of $r$ vertex labels certifies feasibility. The reduction gives NP-hardness for the full question under ordinary bit complexity. It also preserves the target dimension, and on a nonempty graph the largest feasible dimension equals the independence number, with $r=1$ witnessed by a single vertex. [Karp, *Reducibility Among Combinatorial Problems*](https://www2.seas.gwu.edu/~simhaweb/champalg/tsp/papers/KarpOriginal.pdf)

For example, the five-cycle permits $r=2$ by choosing vertices $0$ and $2$. For $r=3$, the support argument would give three mutually nonadjacent vertices, which the five-cycle does not have. The tensor-subrank problem mentioned as motivation has different constraints. [Lean statement](statements/mo-486106.lean) · [Lean proof](proofs/mo-486106.lean)
