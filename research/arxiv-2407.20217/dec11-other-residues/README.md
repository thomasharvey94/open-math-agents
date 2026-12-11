# Petersen templates against other cubic kernels at lengths $15q+r$

Fix an integer $q\ge1$ and a residue $2\le r\le13$. On a Petersen graph choose the $r$ edges specified in [the template list](templates.json) to have length $q+1$, and give the other edges length $q$. Each template distributes its long-edge incidences as evenly as possible among the ten vertices. The numbering is zero-based in lexicographic order of the endpoint pairs in NetworkX's standard Petersen graph.

For a kernel $D$ define $F_{D,k}(x)=\sum_S\prod_{e\in S}x_e$, where $S$ ranges over $k$-edge sets whose deletion leaves $D$ connected. We compare the *same* fixed Petersen template, simultaneously in all degrees, against the thirteen other three-edge-connected cubic kernels on ten vertices with $\sum_e x_e=15q+r$ and nonnegative integer lengths. This comparison leaves optimization among different subdivisions of the Petersen graph as a separate problem.

**Result.** For every $q\ge1$, all seven template coefficients dominate the corresponding coefficients of every competing kernel. An unbalanced competitor loses strictly in degree three. A separate exact enumeration verifies that a balanced competitor loses strictly in degree six. Thus for independent per-link survival $0<h<1$ the template has strictly greater all-terminal reliability, since the coefficient weights $h^{m-k}(1-h)^k$ are all positive. [Balanced degree-six verification](../dec11-petersen-density/kernel_ties.py)

## The three-edge coefficient for all lengths

Put $m=15q+r$, $\mu=m/15$, and write $x=\mu\mathbf1+w$, where $\sum w_i=0$. The rank-three upper bound $F=e_3-\sum_v\prod_{e\ni v}x_e$ omits only the ten vertex stars. Its nonnegative root $F^{1/3}$ is concave since the allowed triples are matroid bases. The constant term and all linear coefficients at the uniform point agree on these simple cubic kernels. The Petersen graph has exactly the ten star triads, so its relaxed value is the actual value. [Basis-exchange and concavity details](../dec11-petersen-other/README.md) · [Brändén and Huh](https://arxiv.org/abs/1902.03719)

For a **balanced** vector $x=q\mathbf1+1_R$, let $d_v$ be the number of selected edges at vertex $v$. The elementary symmetric polynomial $e_3(x)$ depends only on $q,r$. The total cost of its forbidden stars is

$$10q^3+2rq^2+q\sum_v\binom{d_v}{2}+\sum_v\binom{d_v}{3}.$$

Both binomial sums are minimized at fixed $\sum_v d_v=2r$ by degrees differing by at most one, since their first finite differences are nondecreasing for integers $0,\ldots,3$. The listed Petersen templates attain that minimum. All balanced competing kernels therefore satisfy the desired cubic comparison.

An **unbalanced** integer vector satisfies $\|w\|^2\ge S_b+2$, where $S_b=r(15-r)/15$ is the minimum squared deviation attained by balanced vectors. In fact, a unit transfer from an entry $a$ to $b$ with $a\ge b+2$ reduces the sum of squared entries by $2(a-b-1)\ge2$. Let $w'$ be the positive rescaling of $w$ to $\|w'\|^2=S'=S_b+2$. The relaxed cubic cannot increase on a ray away from $\mu\mathbf1$. Its cube root is concave and has zero first derivative in every zero-sum direction there. Thus $F(x)\le F(\mu\mathbf1+w')$. This radial comparison also holds for an endpoint having zero coordinates by continuity.

Let $N$ be the unsigned vertex-edge incidence matrix and $H$ the Hessian of $F$ at $\mathbf1$. Then $H=13(J-I)-A$ for the line-graph adjacency $A=N^TN-2I$. For every deviation $u$ of sum zero the exact cubic expansion is

$$F(\mu\mathbf1+u)=445\mu^3-\frac{\mu}{2}\big(11\|u\|^2+\|Nu\|^2\big)+F(u).$$

For the template deviation $w_b$, the vertex coordinates of $Nw_b$ are centered integers of two consecutive values. Therefore $\|Nw_b\|^2\le10/4$. The replay also checks the exact lower bound $F(w_b)\ge-1/2$ for each of the twelve displayed templates.

The remaining cubic term has a graph-independent bound. Newton's identity gives $e_3(u)=\sum u_i^3/3$ at zero sum, hence $|e_3(u)|\le\|u\|^3/3$. For each star $(a,b,c)$,

$$|abc|\le\frac{(a^2+b^2+c^2)^{3/2}}{3\sqrt3}
\le\frac{\|u\|}{3\sqrt3}(a^2+b^2+c^2).$$

Each coordinate occurs in two stars. Thus $|F(u)|\le(1/3+2/(3\sqrt3))\|u\|^3<3\|u\|^3/4$ for $u\ne0$. Here $S'\le23/4$ and $(23/4)^{3/2}<14$. The template's quadratic advantage is at least $(11-5/4)\mu=39\mu/4$. For $\mu\ge17/15$ the full advantage is therefore strictly greater than

$$\frac{39}{4}\frac{17}{15}-\frac12-\frac34\cdot14=\frac1{20}>0.$$

This proves strict cubic dominance over *every* unbalanced competitor in the stated range.

## Strict comparisons for sufficiently long networks

For degree $k\in\{4,5,6\}$ the exact homogeneous support inequalities give $F_{D,k}(x)\le U_{D,k}\mu^k$. For each kernel, $U_{D,k}$ is recomputed from a recorded positive tangent point. For the chosen Petersen edge set $R$, direct expansion yields

$$P_{r,k}(q)=\sum_{j=0}^k q^{k-j}
\sum_{S:\,|S|=k,\ P-S\text{ connected}}\binom{|R\cap S|}{j}.$$

The verifier expands $P_{r,k}(q)-U_{D,k}(q+r/15)^k$ after substituting $q=Q+t$. It checks positive rational coefficients in every power of $t$. The following sufficient thresholds take the maximum across all thirteen competing kernels. Every coefficient inequality shown is **strict**, even for nonnegative real competitor lengths. [Exact verifier](residues.py) · [Supporting inequality and witnesses](../dec11-petersen-other/README.md)

| $r$ | Degree 4 | Degree 5 | Degree 6 |
| ---: | ---: | ---: | ---: |
| 2 | 6 | 3 | 2 |
| 3 | 6 | 3 | 2 |
| 4 | 7 | 4 | 2 |
| 5 | 7 | 4 | 3 |
| 6 | 7 | 4 | 3 |
| 7 | 8 | 4 | 3 |
| 8 | 8 | 4 | 2 |
| 9 | 7 | 4 | 2 |
| 10 | 7 | 3 | 2 |
| 11 | 6 | 3 | 2 |
| 12 | 6 | 3 | 2 |
| 13 | 5 | 2 | 2 |

In particular **$q\ge8$ works uniformly** for every residue. Degrees zero and one are common to all competitors. For degree two every pair is allowed in these kernels, so balancing integer lengths maximizes $e_2(x)=((\sum x)^2-\sum x_i^2)/2$.

## Finite comparison

For each individual kernel and degree, only the sizes below its own sufficient threshold need an integer check. The job generator sets up 458 such problems. It verifies graph automorphisms explicitly before using their orbits to choose representatives of extreme edges. The checker first evaluates every balanced template on the competitor by multilinear substitution of $q$ or $q+1$ independently in its polynomial.

For an unbalanced vector, either its largest coordinate $t\ge q+2$ is fixed on a representative edge with all other coordinates in $[0,t]$, or its largest coordinate is at most $q+1$ and its minimum $t<q$ is fixed with the others in $[t,q+1]$. Both classes are searched exhaustively. A branch fixes more coordinates while preserving the total sum. At every node the implementation evaluates the polynomial and free-coordinate derivatives **exactly** at the conditional barycentre, where the free coordinates share the remaining total equally. The tangent to the concave $k$-th root bounds the node by a linear maximization over the remaining capacity intervals. Greedily allocating available length in descending derivative order gives its exact optimum. A branch is discarded only after an integer product comparison. The optional floating-point prefilter can only decline to discard a branch. All 458 output rows passed, covering 1,968 extreme-edge orbit choices and 92,331,189 search nodes, with 79,848,437 nodes certified directly. [Finite checker](finite.cpp) · [Job generator](jobs.py) · [Replay results](finite-output.txt)

Run `python residues.py` and `python jobs.py` with NetworkX installed, followed by `bash run.sh` with a C++17 compiler. The directories `dec11-petersen-density` and `dec11-petersen-other` provide the audited kernel list and supporting points. The finite checker adapts the conditional-barycentre implementation developed for the Petersen kernel in [the neighboring calculation](../dec11-petersen-finite/check.cpp).

An independent standard-library replay reconstructs the cuts from vertex subsets, verifies the edge automorphism orbits, recalculates the thresholds and checks all 458 completed jobs. Run `python audit_finite.py` from this directory. [Independent calculations](audit_finite.py) · [Audit scope](finite-audit.md)
