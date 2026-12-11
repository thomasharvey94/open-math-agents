# Certifying the layout when failures share a common cause

Consider a designer placing $m$ physical links between $m-5$ sites. All sites, including repeaters on a chain, must stay connected. Suppose that conditional on the number of failed links, their labels form a uniformly random subset of that size. The failures can be correlated. If $m=15q$, uniformly subdividing each Petersen edge into $q$ links maximizes availability for every such outage distribution.

For example, with 30 links and 25 sites, compare two synthetic operating conditions with exactly the same expected number of failures (0.6). Independent 98% link survival gives all-site connectivity of **99.3382%**. If 85% of the time nothing breaks and 15% of the time four uniformly located links fail, the best possible connectivity is **95.7718%**. The layout is identical. The roughly 3.57 percentage point difference comes entirely from the failure law. Spatial storms that preferentially affect particular pairs of links require a different model.

## Why the comparison includes graphs with bridges

Write $N_k(G)$ for the number of connected outcomes after exactly $k$ failed links. The [tangent certificate](README.md) bounds these counts on bridgeless graphs. For a graph with a bridge, contract that bridge to obtain $H$, select a nonbridge $e$ in $H$, and insert the freed vertex into $e$ by subdivision to form $G'$. Such an $e$ exists at this excess. The two new links are labeled by the original bridge and the old $e$.

Condition on all edges other than those two. In the contracted graph with $e$ omitted, let the surviving edges be $S$. If $S$ already spans and connects $H$, the old design needs the bridge to survive, whereas the new design needs at least one of the two links. Among states with exactly one of these links lost, the new design gains exactly one connected state. If $S$ has two components that $e$ joins, both designs need both links. Otherwise neither design can connect. This reasoning includes the case of a loop $e$. The other bridges stay bridges, and the subdivided nonbridge makes no new bridge. Hence iteration ends at a bridgeless graph with every $N_k$ at least as large. Strict improvement holds at one deletion because $H-e$ is connected when every other edge survives.

For any exchangeable failure law the availability is $\sum_k \Pr(K=k)N_k(G)/\binom{m}{k}$. Thus the simultaneous bounds on counts prove the result. Uniqueness for independent survival in $(0,1)$ follows as in the main proof. A failure law supported on only a few sizes can give ties.

## Guaranteed designs for every link budget of 15 or more

Write $m=15q+r$ with $0\le r<15$ and $q\ge1$. Give $r$ Petersen chains length $q+1$ and all others length $q$. For any modeled exchangeable outage law, the [exact design tool](design_gap.py) selects the best of all these balanced placements. It also gives an upper bound on what *any* network with the same budget can achieve. At each deletion size use $\lfloor c_k(m/15)^k\rfloor$ from the tangent certificate, capped by $\binom{m}{k}$. At two deletions use the exact balanced maximum from $N_2=(m^2-\sum_e x_e^2)/2$ on every cubic representative. For seven or more deletions the network has too few surviving edges to be connected. Combine these bounds with the given outage probabilities. The upper bounds for different sizes can come from different relaxations, so a strict gap need not be attainable.

For **38 links and 33 sites**, independent 95% survival gives an achievable **91.0210%** and an unrestricted upper bound of **91.2426%**. Even perfect topology optimization could gain at most **0.222 percentage points** over the supplied design. With exactly four uniformly random failures the analogous bounds are **67.6800%** and **68.6324%**. Run `python design_gap.py 38 --survival 19/20` or `python design_gap.py 38 --failed 4` to obtain the endpoint list, chain lengths and counts. No geographic restrictions, junction degree costs or site outages are included.

## An a priori multiplicative guarantee

Choose the $r$ long chains uniformly at random. Every admissible set of $k$ broken chains has the same expected product of lengths,

$$a_k=\sum_j\frac{\binom{k}{j}\binom{15-k}{r-j}}{\binom{15}{r}}(q+1)^j q^{k-j}.$$

The expected count is $c_k a_k$, whereas an unrestricted layout has count at most $c_k(m/15)^k$. Some single balanced layout does at least as well as the average for the specified operating law. Thus the selected layout attains at least $\min_{0\le k\le6}a_k/(m/15)^k$ times optimum. This minimum is at $k=6$: the $a_k$ are the normalized elementary symmetric means of the 15 lengths; Maclaurin's inequalities give $a_k^{1/k}\le a_{k-1}^{1/(k-1)}\le a_1$. For fixed $r$ the ratio also improves with $q$, since $d a_k/dq=k a_{k-1}$ and $a_1a_{k-1}\ge a_k$.

The following floors are rounded down and take the worst of all 15 residues and all exchangeable outage laws. They are fractions of the best available service probability. For independent trials the probabilities themselves can get small when many intermediate sites must stay connected.

| Physical link budget | Guaranteed fraction of optimum |
| --- | ---: |
| At least 15 | 87.6415% |
| At least 30 | 95.6563% |
| At least 45 | 97.8012% |
| At least 75 | 99.1117% |
| At least 150 | 99.7570% |
| At least 300 | 99.9363% |

The exact probabilities from the design tool generally give tighter certificates for the specified outage law. The table follows directly by evaluating the displayed sum with integer binomial coefficients over $r=0,\ldots,14$.
