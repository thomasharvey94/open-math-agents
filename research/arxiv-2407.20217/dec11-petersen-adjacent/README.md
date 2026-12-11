# The Petersen allocation at $15q-1$ and $15q+1$ links

Fix the Petersen kernel. For **every integer $q\ge1$**, a balanced length vector with fourteen coordinates $q$ and one coordinate $q+\sigma$, $\sigma\in\{-1,1\}$, simultaneously maximizes all seven connected-deletion counts among nonnegative integer length vectors of total $15q+\sigma$. The proof permits zero lengths, which represent contractions when the zero chains form a forest. All balanced vectors give isomorphic graphs by edge transitivity. Every other vector has a strictly smaller two-failure count, hence strictly smaller all-terminal connectivity probability for every common link survival $0<p<1$.

This is the Petersen-kernel part of the adjacent-size assertion in Landgren and Steif’s Conjecture 2. Their Proposition 2.2 excludes bridged optimizers. Theorem 5.2(b) represents each bridgeless graph, up to reliability equivalence, by a weak subdivision of a three-edge-connected cubic kernel. Part (c) says that when the original graph has no such weak distillation, every equivalent representative obtained that way is imbalanced with a zero chain. A strict inequality for imbalanced representatives therefore excludes that original graph as well. The other thirteen cubic kernels require the companion comparison. [Landgren and Steif, §§5, 10.2](https://arxiv.org/html/2407.20217v2)

## The tangent bound

For $k=0,\ldots,6$ let $F_k(x)=\sum_S\prod_{i\in S}x_i$, summing over $k$-edge deletion sets leaving the Petersen graph connected. In a connected surviving configuration every broken chain has precisely one failed physical link. Choosing its position gives exactly $F_k(x)$ connected configurations with $k$ physical failures. Larger $k$ cannot occur. The seven counts at the all-ones vector are $(1,15,105,445,1230,2172,2000)$.

The connected $k$-deletions are the bases of the rank-$k$ truncation of the cographic matroid. The basis generating polynomial of any matroid is log-concave on the positive orthant. Its $k$th root is concave by homogeneity. For $k>0$, at a nonnegative supporting point $u$ with $F_k(u)>0$, the tangent bound and Euler’s identity give

$$F_k(x)\le\frac{(\nabla F_k(u)\cdot x)^k}{k^k F_k(u)^{k-1}}.$$

The boundary case follows by continuity from positive $u$. Scaling the supporting point has no effect on this inequality. [Anari, Oveis Gharan and Vinzant](https://arxiv.org/abs/1807.00929)

Write $B=F_k(\mathbf1)$ and $A=kB/15$. The Petersen automorphisms act transitively on its edges, so all first partials at $\mathbf1$ equal $A$. Multi-affinity gives the balanced value $T=Bq^k+\sigma A q^{k-1}$. For $k=0,1$ this value is constant at fixed total. For $k=2$ every pair of distinct edges is eligible. Thus $F_2(x)=((\sum x_i)^2-\sum x_i^2)/2$, which strictly favors balanced vectors at fixed integral total.

For $\sigma=+1$ any imbalanced integral vector has a coordinate at most $q-1$. For $\sigma=-1$ it has one at least $q+1$. Call that edge zero by edge transitivity. Averaging any $x$ over the automorphism group gives its constant vector and can only increase $F_k$ by concavity of the root. Moving from $x$ toward this constant vector therefore gives a vector on the boundary $x_0=q-\sigma$ with $F_k$ at least the original value. The other coordinates on this boundary sum to $14q+2\sigma$. With $g=\nabla F_k(u)$, it is sufficient to show, for each $i\ne0$,

$$[(q-\sigma)g_0+(14q+2\sigma)g_i]^k\le k^kF_k(u)^{k-1}T.$$

## One certificate for infinitely many integer budgets

Use an integer-coefficient vector of quadratic polynomials $u_i(q)$. The exact verifier expands the difference of the two sides for each gradient index and checks every coefficient after writing $q=Q+t$ is nonnegative. It also checks nonnegativity of all $u_i$ for $q\ge Q$ and strict positivity for $i\ne0$. Some eligible sets avoid edge zero, so $F_k(u)>0$ throughout. This proves the bound for the entire stated range.

| Degree $k$ | $Q$ for $15q-1$ | $Q$ for $15q+1$ |
|---:|---:|---:|
| 2 | 1 | 1 |
| 3 | 1 | 1 |
| 4 | 2 | 1 |
| 5 | 3 | 1 |
| 6 | 4 | 1 |

To obtain these supporting points, start with $u_i(q)=q^2+\sigma a_iq+b_i$, then clear denominators. Let $H$ be the Hessian of $F_k$ at $\mathbf1$. Take $a_0=-1$, $\sum_i a_i=1$, and make $(Ha)_i$ constant over $i\ne0$. Take $b_0=0$, $\sum_i b_i=0$. Choose $b$ to make $(Hb)_i+\sum_{S\ni i}\sum_{\{j,h\}\subset S\setminus\{i\}}a_j a_h$ constant over $i\ne0$. The construction balances the first two nonconstant terms of the gradient in the unconstrained coordinates. The final rational inequalities alone certify the chosen points. [Supporting polynomials](polynomials.json) · [Exact polynomial replay](tangent.py)

For each small residual case check a stored integer point directly. Three cases use the boundary $x_0=q+1$ as above. In the other three, integrality gives an additional edge $j\ne0$ with $x_j\le q-1$ whenever $x_0\ge q+1$ and $\sum x_i=15q-1$. Test each of the fourteen choices of $j$. Put $g_*=\max_{i\ne j}g_i$. The linear form on this whole region is bounded by

$$(q+1)g_0+(14q-2)g_*+(q-1)\max(0,g_j-g_*).$$

Raising this value to the $k$th power and comparing with $k^k F_k(u)^{k-1}T$ certifies each point. These 45 checks use integer arithmetic. [Small witnesses](points.json) · [Optional witness-search code](finite.py)

## Independent verification

Run `python tangent.py` and `python independent.py` with Python 3 and its standard library. The first verifier constructs eligible sets by reachability, reconstructs its rational points via exact linear algebra and expands the tangent polynomials. The second starts from vertex cuts, computes values and gradients on all eligible deletion sets directly at integer budgets, and verifies outward integer finite differences through degree $2k^2-k$. Newton expansion into $\binom{q-Q}{j}$ proves nonnegativity at every larger integer. Both verifiers check all 10 polynomial families and 45 small supporting points. The first verifier's nonnegative monomial coefficients also apply to real $q$ above each listed threshold. Integrality of the length vector remains essential to the theorem. [Independent audit](independent.py)

Recent related work characterizes candidates in the rare-failure regime. Romero proves nonexistence of a uniformly best simple graph for corank six on $15s+4$ vertices, corresponding to $15s+9$ edges. That result concerns a different residue. [Brand, Cohen, Haber and Barzel](https://arxiv.org/abs/2603.01256) · [Romero, *Networks* 87 (2026), 247–256](https://doi.org/10.1002/net.70022)
