# The optimal network with 15q independent links and 15q−5 terminals

For every integer $q\ge1$ and every common link survival probability $0<p<1$, the **unique most reliable connected multigraph**, up to isomorphism, is the Petersen graph with every edge replaced by a chain of $q$ links. All original and intermediate terminals must stay connected. Parallel links and loops are permitted in the competing designs. This establishes the $m=15q$ case of Landgren and Steif's Conjecture 2. The proof below combines published theorems with a finite, exact certificate. The case $q=1$ already has published work. [Landgren and Steif, Sections 5 and 10.2](https://arxiv.org/html/2407.20217v2) · [Rela, Robledo and Romero on the Petersen graph](https://pmu.uy/pmu17/pmu17-0231.pdf)

For example, with 30 links and 25 terminals, keep the ten Petersen junctions and place one intermediate terminal on each of its fifteen connections. This single design maximizes all-terminal connectivity at every survival probability. It also maximizes the number of connected outcomes at each possible number of deleted links among bridgeless competitors. For the design the counts at zero through six deletions are $c_k q^k$, where $(c_0,\ldots,c_6)=(1,15,105,445,1230,2172,2000)$. Its reliability is $\sum_{k=0}^6 c_kq^k p^{15q-k}(1-p)^k$.

## Reducing every competing design to a small graph

By Proposition 2.2 of Landgren and Steif, an optimal connected graph with this positive excess is bridgeless. Their Proposition 5.1 and Theorem 5.2(b) give an equivalently reliable weak subdivision of a 3-edge-connected cubic graph $D$ of excess five. Equivalence preserves the counts at each deletion size. Such a $D$ is simple, has ten vertices and fifteen edges, and belongs to one of fourteen isomorphism classes. The fifteen chain lengths $x_e$ are nonnegative integers summing to $m$. A zero length contracts its edge as prescribed in a weak subdivision. [Distillation and equivalence theorems](https://arxiv.org/html/2407.20217v2#S5)

For $0\le k\le6$ define

$$f_{D,k}(x)=\sum_{|F|=k,\ D-F\ \mathrm{connected}}\ \prod_{e\in F}x_e.$$

A connected outcome can lose at most one link in each positive-length chain, since two losses isolate interior vertices. A chain with one lost link leaves any remaining segments attached to its endpoints but cannot connect the endpoints. Connectivity is consequently equivalent to connectivity of $D-F$ for the set of broken chains, with the intact zero-length edges contracted. Each broken chain offers $x_e$ choices of lost link. No term with a zero-length broken chain contributes. This proves the formula for counts, including boundary allocations. Seven deletions would leave fewer than the $n-1$ links needed to connect all terminals.

## An upper certificate valid for all real allocations

The deletion sets preserving connectivity are the independent sets of the cographic matroid. For $1\le k\le6$, their size-$k$ sets are the bases of the rank-$k$ truncation. Thus $f=f_{D,k}$ is a homogeneous degree-$k$ matroid basis polynomial and is log-concave on the positive orthant by Anari, Oveis Gharan and Vinzant. [Multivariate basis-polynomial log-concavity](https://arxiv.org/abs/1807.00929)

Let $a$ be a strictly positive trial point, $V=f(a)$ and $M=\max_e\partial_e f(a)$. For $x>0$ with $\sum_e x_e=15$, scale it to $y=x(V/f(x))^{1/k}$. Then $f(y)=f(a)$. The tangent inequality for $\log f$ gives $\nabla f(a)\cdot y\ge\nabla f(a)\cdot a=kV$, using Euler's identity. Since $\nabla f(a)\cdot x\le 15M$, rearranging yields

$$ f(x)\le\frac{(15M)^k}{k^k V^{k-1}}. $$

Continuity covers nonnegative $x$. A single integer trial point gives a bound for the entire simplex. The [certificate file](tangents.json) supplies a positive integer trial point for each of the fourteen graphs and six degrees. The [exact verifier](certify.py) directly enumerates eligible deletions, calculates all partial derivatives by multiplying integer coordinates, verifies Euler's identity and checks

$$ (15M)^k\le c_k k^k V^{k-1} $$

for all 84 records. It independently recovers $c_k=f_{P,k}(\mathbf1)$ for Petersen $P$. No numerical search tolerance enters these comparisons. The [certificate generator](optimize.py) uses a floating-point iteration to propose points; each accepted point passes the integer test.

## Scaling and uniqueness

For $m=15q$, scale any competitor's chain vector by $1/q$. Homogeneity shows $f_{D,k}(x)\le q^k c_k$ for every $k$ simultaneously. The target design reaches equality throughout. All probability weights $p^{m-k}(1-p)^k$ are positive, so equality of reliability forces equality of every coefficient. Because $D$ is 3-edge-connected, every pair of deletions is admissible in $D$ and $f_{D,2}(x)=(m^2-\sum_e x_e^2)/2$. Equality with the target forces all fifteen lengths to be $q$. At equal lengths the sixth coefficient is proportional to the number of spanning trees of $D$. Direct enumeration gives 2,000 trees only for Petersen among the fourteen kernels. Finally, a positive-length subdivision of this cubic, 3-edge-connected kernel has only trivial edge shifts, so its graph-equivalence class contains only its isomorphism type. Landgren and Steif give this fact explicitly in the proof of Theorem 5.2(c), Case 1. This proves uniqueness among the original graphs.

## Replaying the finite part

Run `python kernels.py` and `python certify.py` with NetworkX. The [graph generator](kernels.py) numbers each newly discovered neighbor consecutively while processing vertices in breadth-first order. At a vertex it considers every admissible choice of already discovered neighbors and every possible number of new neighbors, filling the degree to three. Every connected simple cubic graph admits such a numbering. Exact isomorphism tests remove repeats. This yields 19 connected cubic classes and 14 with edge connectivity three. A second graph list produced by nauty 2.9.3 with `geng -c -d3 -D3 10` agrees class by class. The verifier enumerates nontrivial vertex cuts and tests retained-edge connectivity directly, independently of the certificate generator's spanning-tree-complement method. [nauty](https://pallini.di.uniroma1.it/)
