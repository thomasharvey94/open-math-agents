# Finding a large graph's Fiedler vector from sparse features

An engineer clustering users or partitioning a network may have a sparse feature table S and a sparse feature affinity B even when the resulting vertex affinity S B Sᵀ is far too large to store. Shift-invert iteration can find the slowest nonconstant mode of the graph, but it repeatedly solves systems with L + cI, where L is the vertex Laplacian and c is positive. The question asks how to make these solves practical. [Original question](https://mathoverflow.net/questions/143288)

The proof gives two options. A known quadratic-form approximation to L retains a quantitative guarantee after a shift. When both factors have nonnegative entries and B is symmetric, a sparse system with one auxiliary vertex per feature gives a preconditioner directly from the factors. Its generalized condition number is at most three for an exact application, and this constant is sharp over the stated inputs. With diagonal B the construction is exact. Setup and the cost of solving the auxiliary system determine whether it pays for itself in practice. [Derivation and formal results](formal/README.md)

## Measured recommendation data

MovieLens 100K records 100,000 ratings from 943 users. We built S from ratings of four or five and gave each retained film unit total feature mass. B links consecutive films within each genre, ordered by release year and film identifier, and includes a unit diagonal. One user had no qualifying ratings. The graph has 942 users and 1,447 retained films. S and B have 55,375 and 6,219 stored entries. The lifted system has 117,911, and its sparse LU factors have 3,604,242. This affinity construction and the clustering task are examples supplied here. GroupLens provides the underlying ratings. [Data and terms](https://grouplens.org/datasets/movielens/100k/)

| Shift-invert Fiedler computation | Inner CG iterations across 37 solves | Eigensolve time on one machine |
|---|---:|---:|
| Unpreconditioned | 7,254 | 0.449 s |
| Row degree plus shift | 666 | 0.045 s |
| Feature lift | 443 | 0.49 s, plus 0.29 s factorization |

All three methods returned 0.146148433 for the Fiedler eigenvalue. The lift needed the fewest iterations. The degree preconditioner was fastest because its inverse action is a division per vertex and this lifted factorization incurred substantial fill. Hardware, sparse ordering and solver tolerances influence timings.

## Where the lift and group reduction help

In a synthetic chain of 180 feature groups with 100 members each, eight right-hand sides took 1,635 CG iterations unpreconditioned, 1,504 with the degree preconditioner and 119 with the lift. The respective solve times were 0.138, 0.137 and 0.027 seconds, with about 0.003 seconds to factor the lift. Each solve's measured relative residual was below 10⁻¹⁰.

With one feature per vertex membership, all members of a group see the same affinity row. Decompose each right-hand side into its group mean and within-group deviation. On the deviation subspace L + cI acts diagonally with the shifted group degree. For a chain of groups the means solve a tridiagonal system. This gives a direct solve for **4,000,000 vertices**, grouped into 40,000 features of size 100, without forming any of the **1,199,980,000** nonzero vertex-affinity entries. Streaming every reconstructed residual gave a relative residual of 7.99 × 10⁻¹³. The Fiedler eigenvalue was 1.66532594 × 10⁻⁶, with eigenvector residual below 8 × 10⁻¹³. Separation from every within-group mode was checked. This scaling example uses a synthetic chain with disjoint memberships. The source describes a different graph with about ten million features and supplies no data for it.

## Replay

Install Python, NumPy, SciPy and threadpoolctl. Download the original MovieLens 100K ZIP and leave it compressed. From this directory run

```sh
python benchmark/networks.py /path/to/ml-100k.zip
python benchmark/check_small.py
python benchmark/group_chain.py
```

The first command verifies the source archive's SHA-256 and runs both ordinary graph comparisons. The second compares 24 random graph lifts with independent dense elimination, checks another 24 diagonal-feature cases, and reproduces the near-sharp factor 2.99997 on two vertices. The third streams the four-million-vertex test. It accepts `--groups` and `--members` for smaller runs.
