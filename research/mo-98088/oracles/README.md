# Exact checks for population-weighted Euclidean trees

Normalize each terminal weight to a population share $p_i$. A tree edge whose cut has share $p(S)$ costs its length times $\sqrt{p(S)(1-p(S))}$. Dividing the original edge price by total population gives this convention. [Matteo Mainetti’s problem](https://mathoverflow.net/questions/98088/node-weighted-euclidean-steiner-trees)

## Terminals on a line

Sort the coordinates $x_1\leq\dots\leq x_n$ and write $P_k=\sum_{i\leq k}p_i$. An optimal tree is the consecutive path and its exact cost is

$$\sum_{k=1}^{n-1}(x_{k+1}-x_k)\sqrt{P_k(1-P_k)}.$$

Use the space of functions on terminal labels with squared norm $\sum_i p_i f(i)^2$. The balanced terminal injection $g_i=1_{\{i\}}-p_i\mathbf1$ gives each tree edge with cut $S$ a vector of norm $\|\sum_{i\in S}g_i\|=\sqrt{p(S)(1-p(S))}$. At a coordinate threshold, the signed vectors on all crossing edges sum to the injections of the terminals to its left. This holds by cancellation at every internal vertex. The triangle inequality lower-bounds the sum of crossing prices by the prefix price. Integrating over thresholds counts every edge price times its length, and the sorted path attains the bound. Equal coordinates give zero-length links. For terminals collinear in a larger Euclidean space, orthogonal projection to the line weakly shortens every edge, so the same optimum holds.

## Three terminals

There is one three-leaf topology. A terminal that lies on the route between the others can occupy the junction by a zero-length edge. Let $a_i=\sqrt{p_i(1-p_i)}$ and minimize $C(x)=\sum_i a_i\|P_i-x\|$. The subgradient condition puts the junction at a distinct $P_i$ exactly when the vector sum of the two other unit directions, weighted by $a_j,a_k$, has norm at most $a_i$. Equivalently,

$$2 a_j a_k\cos(\angle P_i)\leq a_i^2-a_j^2-a_k^2=-2p_jp_k.$$

The implementation compares signs before squaring so the boundary case is exact. With two distinct sites, the optimal junction is at the site with greater aggregate star weight, with either endpoint valid at equality. The all-coincident cost is zero. For distinct collinear points, the middle point satisfies the population-weighted corner condition. [Weighted Fermat–Torricelli equilibrium and vertex conditions](https://www.heldermann-verlag.de/jgg/jgg19/j19h1zach.pdf)

Otherwise, the unique minimizing junction is interior and the exact normalized cost is

$$C^2=\sum_{i<j}p_i p_j\|P_i-P_j\|^2+4\sqrt{p_1p_2p_3}\,\operatorname{area}(P_1P_2P_3).$$

For the derivation with arbitrary positive star weights, put $c_{ij}=(a_i^2+a_j^2-a_k^2)/2$ and let $r_i$ be the junction distances. The force vectors sum to zero, so the cosine between branches is $-c_{ij}/(a_i a_j)$. Put $\sigma=\sqrt{a_i^2a_j^2-c_{ij}^2}$, the common magnitude of the two-force cross products. Expanding $\sum c_{ij}\|P_i-P_j\|^2$ by the cosine rule shows that the difference from $C^2$ is $2\sigma^2\sum_{i<j}r_i r_j/(a_i a_j)=4\sigma\operatorname{area}$. In the population model $c_{ij}=p_i p_j$ and $\sigma=\sqrt{p_1p_2p_3}$. The implementation returns rational radicands and can reconstruct the algebraic junction. In the interior case, the gradient of the explicit minimized $C^2$ with respect to each $P_i$ points along $P_i-x$. This follows by differentiating at the unique minimizing junction where the gradient in $x$ vanishes. Intersect two of these lines to recover $x$.

## Reproduce the checks

Run `python oracles/test_oracles.py` from the research directory with NumPy, SciPy and SymPy. Exact branching and cost bounds use integer arithmetic and `Fraction`. The tests compare exact collinear costs against both solvers and check 21 three-terminal certificates, including a population-unequal interior solution, coincident sites and exact corner equality in three dimensions. The square test has per-topology exact costs. With side $s$ and equal shares, adjacent-pair topologies cost $s(1/2+1/\sqrt2)$ and the diagonal-pair topology costs $s\sqrt{3/2}$. Convex symmetry reduces adjacent-pair layouts to two junctions on the axis between opposite side midpoints. With side-to-junction distance $t$, the objective is $4(\sqrt3/4)\sqrt{t^2+s^2/4}+(s-2t)/2$, minimized at $t=s/(2\sqrt2)$. Symmetry puts both diagonal-pair junctions at the centre. A separate polygonal linear program cross-checks all three topologies on an asymmetric four-terminal instance.

## What the Oregon calculation measures

The reproducible input is six county population centres from the 2020 Census. Each county's population is concentrated at its mean centre for this model. The coordinates are projected with fixed factors of 79 km and 111 km per degree and rounded to metres. The certificate's micrometre endpoints describe the frozen mathematical input. A terminal-coordinate shift of $\varepsilon_i$ changes either model optimum by at most $\sum_i a_i\varepsilon_i$ when the moved sites are terminal leaves. For a terminal-only tree one can instead sum the edge prices times the displacement bound at each endpoint. Geographic accuracy and traffic data govern the accuracy of a physical estimate. [2020 Census Oregon county file](https://www2.census.gov/geo/docs/reference/cenpop2020/county/CenPop2020_Mean_CO41.txt) · [Census method](https://www.census.gov/geographies/reference-files/time-series/geo/centers-population.html)

The objective applies square-root pricing to population-product demand. Independent selection of trip endpoints gives a crossing-pair rate proportional to $p(S)(1-p(S))$, with all travel routed on unique tree paths. Actual trip rates, road widths, terrain, rights of way, land acquisition and construction costs would change the design model. The benchmark lets the free junctions go anywhere and uses straight Euclidean edges. It compares with every tree whose junctions are restricted to the same six terminal sites. An existing-road baseline would need its own permitted links and cost model.

The frozen example verifies a free-junction optimum of **[71049.359322, 71049.359355]** normalized metres across 105 labelled topologies. The best terminal-only tree costs about **72333.861181** across 1,296 trees, so the reduction in this objective is **1.775796%**. The next topology lower bound is over **105.13 normalized metres** above the best witness's upper bound, and exact segment tests find intersections only where the winning witness joins adjacent edges. One branch point is **0.000302 m** from Marion's population centre in the witness. That edge is below the input resolution, so the distinct field locations suggested by the abstract diagram are the three other junctions. The calculation enumerates topologies exponentially and the interval gap, checked by rational arithmetic, is the meaningful accuracy measure for the numerical optimizer.
