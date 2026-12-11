# One to five terminals with five excess links

For independent links with common survival probability $0<p<1$, the following designs uniquely maximize the probability of keeping every terminal connected. Multiplicities count distinct physical links. A single vertex remains connected even when all its loops fail.

| Terminals | Links | Optimal topology | Counts of connected subsets from size $n-1$ to $n+5$ |
|---:|---:|---|---|
| 1 | 6 | Six loops on the sole vertex | 1, 6, 15, 20, 15, 6, 1 |
| 2 | 7 | Seven parallel links | 7, 21, 35, 35, 21, 7, 1 |
| 3 | 8 | A triangle with multiplicities 3, 3, 2 | 21, 54, 70, 56, 28, 8, 1 |
| 4 | 9 | Double the three edges of a spanning path in $K_4$ | 51, 113, 124, 84, 36, 9, 1 |
| 5 | 10 | $K_5$ | 125, 222, 205, 120, 45, 10, 1 |

Multiply each count by $p^j(1-p)^{n+5-j}$ for its corresponding size $j$ and sum. At $p=0$ all connected graphs with two or more terminals have reliability zero. At $p=1$ all connected graphs have reliability one.

The verifier enumerates all loopless vertex-labeled multiplicities on the $\binom n2$ pairs using combinations with replacement. It partitions them into isomorphism classes under every permutation of the vertices, then counts every physical edge subset of each connected class. It finds 1, 1, 9, 95 and 771 connected isomorphism classes respectively, giving 1, 1, 9, 52 and 235 distinct profiles. The coordinatewise maximum profile is achieved by exactly one class for each size. For $n\ge2$ a loop is strictly inferior to a parallel copy of a spanning-tree edge, as shown in the six-terminal proof. [Verifier](small.py) · [Six-terminal proof](../dec11-six-terminal/README.md)

These five optimizers are balanced weak Petersen subdivisions. Use the outer pentagon $0,\ldots,4$, the inner pentagram $5,\ldots,9$ in cyclic spoke order, and spokes $i(i+5)$. Number edges 0–4 around the outer pentagon, 5–9 by the inner step of two, then 10–14 by spoke order. Contract exactly the following zero-length edges, leaving all other lengths one.

| $n$ | Zero-edge indices |
|---:|---|
| 1 | 0, 1, 2, 3, 5, 6, 7, 8, 10 |
| 2 | 0, 1, 2, 5, 7, 8, 11, 14 |
| 3 | 0, 1, 2, 5, 8, 9, 14 |
| 4 | 0, 1, 3, 5, 6, 7 |
| 5 | 0, 2, 5, 6, 14 |

The verifier checks the contracted sets are forests and compares the resulting multiset of endpoints with the winning graph. Landgren and Steif state the unrestricted structural question as Conjecture 2. The project board credits mattk7 for earlier checks of small Petersen contractions. The calculation here verifies each optimality and uniqueness claim over all connected multigraphs in these five sizes. [Landgren and Steif, §10.2](https://arxiv.org/html/2407.20217v2#S10.SS2) · [Project board](https://lefttosolve.com/p/arxiv-2407.20217)

## What an equal-length subdivision preserves

Replace each edge of a connected $m$-edge $G$ by a path of $\ell$ edges, using distinct new internal vertices and permitting the endpoints of a path to coincide when the old edge was a loop. In a connected surviving configuration each chain has at most one failure. The intact chains must connect the old vertices, and this condition suffices because every surviving part of a once-broken chain is attached to an end. Hence the number of connected configurations with $f$ failures is exactly $\ell^f C_{m-f}(G)$. With $a=p^\ell$ and $b=\ell(1-p)p^{\ell-1}$, the exact probability is

$$R_{G_\ell}(p)=(a+b)^m R_G\left(\frac{p}{p+\ell(1-p)}\right).$$

Thus the optimal base topology stays optimal among common-length subdivisions of bases of the same size, using the effective probability above. For six terminals the two base choices switch at physical link survival $\ell/(\ell+1+\sqrt2)$. The comparison includes every new internal vertex in the connectivity event.

## A stronger exclusion for unrestricted network design

**For $1\le n\le9$, $\ell\ge2$, and every $0<p<1$, an explicit balanced weak Petersen subdivision strictly outperforms the $\ell$-fold uniform subdivision of every $(n,n+5)$ graph.** Both networks have $M=\ell(n+5)$ edges and $M-5$ vertices. Give each of the first $M\bmod15$ Petersen edges length $\lfloor M/15\rfloor+1$ in the order above and give the others length $\lfloor M/15\rfloor$. When some lengths are zero the verifier checks they form a forest. This competitor excludes the simpler subdivision designs from unrestricted optimality; establishing which graph is best among all graphs of the larger sizes is a separate question.

For $m=n+5$, write $\ell=15t+r$, where $t\ge0$ is integral and $2\le r\le16$. Put $q=\lfloor mr/15\rfloor$ and $b=mr\bmod15$. For $0\le f\le6$ let $h_{f,s}$ count connected $f$-deletions of the Petersen graph that include exactly $s$ of its first $b$ edges. A set of $f$ broken chains leaves the graph connected precisely when its complementary intact chains connect the old vertices. Choosing a failure location on each broken chain gives the competitor’s count

$$\sum_{s=0}^f h_{f,s}(mt+q+1)^s(mt+q)^{f-s}.$$

This expression also handles zero chains by assigning weight zero to breaking them. Since the connected graphs have five excess edges, seven or more failures cannot leave a spanning tree.

Subtract $(15t+r)^f C_{m-f}(G)$ for each optimal base profile. The result has degree at most $f$. The verifier expands every polynomial by the binomial theorem and checks its monomial coefficients are nonnegative. It independently checks the forward differences at zero through degree $f$. In the two-failure row the constant coefficient is strictly positive for every residue. In order $n=1,\ldots,9$ the smallest two-failure gaps over the residues are $6,7,7,6,5,4,3,2,1$. All reliability weights are positive in the interior, so the comparison is strict. The effective-probability identity transfers the conclusion from the optimal base profiles to all other bases, including those with bridges or loops.

Run `python small.py` and `python stretch.py` with Python 3 and its standard library. The higher-size profile inputs come from the independently checked six-through-nine classifications. [Integer polynomial replay](stretch.py) · [Six terminals](../dec11-six-terminal/README.md) · [Seven terminals](../dec11-reliability-seven/README.md) · [Eight and nine terminals](../dec11-reliability-eight-nine/README.md)
