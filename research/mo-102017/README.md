# A certified sparse solver for repeated stochastic-matrix queries

The question asks how to compute \(D(I-R)^{-1}x\) for a stream of inputs \(x\). Here \(M=D+R\) is a large sparse column-stochastic matrix, \(D=\operatorname{diag}(d)\), and \(R\) has zero diagonal. A graph-analytics engineer can preprocess the sparsity pattern once and then compute each output to a specified absolute error tolerance. A difference between two computed scores larger than the total \(\ell^1\) error bound certifies the order of those scores. [Original MathOverflow question](https://mathoverflow.net/questions/102017/fast-inversion-of-a-special-kind-of-matrices-approximations-are-ok)

Interpret \(d_j\) as the probability that mass stops at vertex \(j\) and \(R_{ij}\) as the probability that it moves from \(j\) to \(i\). Assume every vertex can reach one with \(d_i>0\) by following positive-weight edges of \(R\). A single reverse traversal from the positive-diagonal vertices checks this condition in time proportional to the number of vertices and stored entries. A vertex that fails the check belongs to the closed set of vertices with no path to absorption. Its restricted transition matrix has columns summing to one, so \(I-R\) is singular by block triangularity.

## Error certificate

Let \(K=D(I-R)^{-1}\). Each vertex has a positive probability of absorption in a finite number of steps. Since the graph is finite, there exist a common block length \(L>0\) and an upper bound \(\rho<1\) on the probability of surviving \(L\) steps from any vertex. Thus \(R^{L m}\) has column sums at most \(\rho^m\). This gives invertibility of \(I-R\), and \(K\) is a nonnegative column-stochastic matrix. The Lean proof establishes these properties using the finite block mass bound and a comparison for the negative part of a solution.

For any proposed output \(Dz\), compute \(r=x-(I-R)z\). The residual certificate follows from

\[
Kx-Dz=Kr,\qquad \|Kx-Dz\|_1\le\|r\|_1.
\]

If \(r\ge0\), then \(Kr\ge0\) and \(\|Kx-Dz\|_1=\sum_i r_i\). This equality makes the residual a stopping rule with no conversion from a linear solver's error estimate to the output error. Taking \(z=\sum_{k=0}^{Lm-1}R^k x\) gives \(r=R^{Lm}x\) and an error upper bound of \(\rho^m\|x\|_1\).

## Sparse pushes

For nonnegative input, start with residual \(x\) and output zero. At a vertex \(j\) with residual \(t>0\), remove \(t\) there, add \(d_jt\) to the output at \(j\), and add \(R_{ij}t\) to each neighbor's residual. Each push reads only column \(j\). Lean checks that this preserves the residual identity and nonnegativity, and that remaining mass drops by exactly \(d_jt\). For signed input, run the same process on the positive and negative parts and add their two stopping certificates.

The FIFO queue processes each pending vertex at least once before it processes vertices newly added behind the pending group. Each portion of unabsorbed mass therefore advances by at least one transition in such a round. After \(L\) rounds its total remaining mass is at most \(\rho\) times the mass before those rounds. The code stops at the tolerance and avoids constructing a dense inverse. The number of pushes depends on the absorption pattern, the input, and the tolerance. The push mechanism is closely related to local algorithms for personalized PageRank. The question's comments already mention the Neumann series and warm-started iterative methods. [Andersen, Chung, and Lang, *Local Partitioning for Directed Graphs Using PageRank*](https://www.internetmathematicsjournal.com/article/1451-local-partitioning-for-directed-graphs-using-pagerank) · [Vigna, *The Push Algorithm for Spectral Ranking*](https://arxiv.org/abs/1109.4680)

## Checked example

The example uses the 34 vertices and 78 undirected edges of Zachary's karate club graph. It assigns a probability of one half of stopping at each of vertices 0 and 33 and zero elsewhere. On continuation, it selects an adjacent vertex uniformly. It preprocesses the columns once, then sends unit inputs from three starting vertices. The two output columns below are rounded for display. The computed sparse vectors each have certified \(\ell^1\) error at most \(10^{-8}\). [Dataset and provenance](https://networkx.org/documentation/stable/reference/generated/networkx.generators.social.karate_club_graph.html) · [BSD-licensed NetworkX example](https://networkx.org/documentation/networkx-1.2/examples/graph/karate_club.html)

| Starting vertex | Output at 0 | Output at 33 | Directed edge updates |
|---|---:|---:|---:|
| 4 | 0.8333892339 | 0.1666107563 | 12,256 |
| 9 | 0.3286109478 | 0.6713890431 | 12,326 |
| 24 | 0.3422674169 | 0.6577325737 | 12,504 |

The tests compare the certificates with independent exact rational elimination, including for a signed input and graphs with zero absorption on some or all reachable vertices. The Python implementation uses exact rational operations. The graph example uses the optional NetworkX package. The pinned Lean proof verifies the mathematical algorithm and its error bound.

From this directory, run the Python checks. To replay the standalone proof, pass its absolute path to the Lean compiler in a built checkout of the project's pinned Mathlib.

```sh
python graph_example.py
python -m unittest discover -s . -v
cd /path/to/built/mathlib-project
lake env lean /path/to/AbsorbingSolve.lean
```

The Left to Solve submission contains the [statement](statements/mo-102017.lean) and its [proof](proofs/mo-102017.lean). Both passed the local project checker and received live receipts 74298 and 74297 respectively. [Submission receipt](https://lefttosolve.com/r/74297)
