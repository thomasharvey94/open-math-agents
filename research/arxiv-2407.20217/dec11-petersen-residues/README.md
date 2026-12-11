# Integer lengths on the Petersen network

For each total $m=15q+r$, $q\ge2$, $1\le r\le14$, one balanced Petersen subdivision strictly beats every unbalanced Petersen subdivision in every connected-deletion count $f_k$, $2\le k\le6$. A balanced design has $r$ chains of length $q+1$ and the others of length $q$. An unbalanced design may have zero chains. The comparisons hold even if the zero-length edges would form a cycle and hence would not describe a physical network. Degrees zero and one are fixed. Consequently the common witness has strictly greater all-terminal reliability for every independent link-survival probability $0<p<1$.

In lexicographic order of the endpoint pairs of the standard NetworkX Petersen graph, the common witness bitmasks for $r=1,\ldots,14$ are

    1, 16385, 16641, 9249, 5665, 21641, 11817, 11945, 24233, 31915, 24251, 28605, 24571, 32255

The smallest endpoint pair is bit zero. In the verifier's own order (outer pentagon, inner pentagram, spokes), the respective indices map to sorted indices $(0,3,5,7,1,10,12,14,11,13,2,4,6,8,9)$. The same mask works in degrees two, three and six for $q=1$. The separate finite check compares every unbalanced allocation for $q=1$ in the other two degrees to the minimum over the balanced Pareto candidates. At a fixed $q$ some Pareto candidate dominates the chosen common mask in all degrees, so this combines into simultaneous dominance there. [Finite checks](../dec11-petersen-finite/README.md)

## Radial restriction

For the shortest independent proof of the infinite tail, run **python radial.py --taylor-only**. It proves the claimed strict comparison simultaneously in all five degrees for all $q\ge5$, using only the radial restriction and Taylor bounds below. The maximum degree-specific threshold at residues 1 through 14 is respectively $2,3,3,4,4,5,5,4,4,3,3,3,3,2$. Coupled with the finite searches through $q=4$, this version needs neither the determinant argument nor the inner-shell enumeration. Those provide a separate check with fewer finite searches.

For each $k$, write $f=f_k$ for the homogeneous multiaffine sum of $\prod_{i\in F}x_i$ over all $k$-sets $F$ of Petersen edges whose deletion leaves it connected. These are bases of a truncation of the cographic matroid, hence $f$ is log-concave for positive lengths. At the equal vector its gradient is constant by edge transitivity. Concavity of $\log f$ makes the equal vector a maximum on its fixed-sum simplex, and ensures $f$ is nonincreasing along any ray away from that vector inside the simplex. This holds up to its boundary by continuity. [Anari, Oveis Gharan and Vinzant](https://arxiv.org/abs/1807.00929)

Put $t=q+r/15$, $z=x-t\mathbf1$, and $R=r(15-r)/15$. The squared Euclidean norm is $R+2L$ where $L=\sum_i d_i(d_i-1)/2$ and $d_i=x_i-q$. For integer lengths, $L$ is nonnegative, and zero exactly at the balanced allocations. A point with $L\ge L_0$ is bounded above by the value at its radial contraction $t\mathbf1+w$ with $\|w\|^2=R+2L_0$. A contraction of a nonnegative point remains nonnegative.

## Exact Taylor bounds

Let $h(S)$ count the admissible deletion sets containing $S$. It gives the mixed derivative of $f$ at $\mathbf1$ for distinct indices $S$. Repeated-index derivatives vanish. If $H$ is the Hessian there, on the zero-sum hyperplane $-w^THw\ge\lambda_k\|w\|^2$, with $\lambda_2,\ldots,\lambda_6=1,11,54,146,200$. The verifier checks this by exact positive-semidefinite elimination in the basis $e_i-e_{15}$. In this basis the Euclidean Gram matrix is $I+\mathbf1\mathbf1^T$.

Write the order-$j$ coefficient tensor as $T_j=\partial^j f(\mathbf1)/j!$. For zero-sum $w$, the following rational bounds hold for $|T_j[w,\ldots,w]|/\|w\|^j$. Columns begin at $j=3$.

| $k$ | 3 | 4 | 5 | 6 |
|---:|---:|---:|---:|---:|
| 3 | 0.5 | | | |
| 4 | 5.5 | 0.6 | | |
| 5 | 25.9 | 5.0 | 0.5 | |
| 6 | 51.2 | 14.5 | 2.6 | 0.3 |

For reproducibility let $Q=I-\mathbf1\mathbf1^T/15$. Flatten the first tensor axis against the remaining $j-1$ and project those remaining axes by $Q^{\otimes(j-1)}$. The resulting flattening has Gram matrix

$$A_{il}=\frac1{(j!)^2}\sum_{s=0}^{j-1}\binom{j-1}s(-1/15)^{j-1-s}
\left(\frac{(k-1-s)!}{(k-j)!}\right)^2s!
\sum_{\substack{|S|=s\\i,l\notin S}}h(S\cup\{i\})h(S\cup\{l\}).$$

To obtain this formula, expand each projection into its identity and constant parts. Choose the $s$ indices identified between the two copies of the tensor. Ordering their common set gives $s!$ choices. On each side separately, a deletion set containing these $s$ indices and the distinguished index has $(k-1-s)!/(k-j)!$ ordered choices for the remaining tuple. The symmetry and idempotence of $Q$ permit one copy of the projection in the Gram product. The verifier checks $b^2I-A$ is positive semidefinite on the zero-sum hyperplane for each tabulated bound $b$. Applying Cauchy–Schwarz and $\|w^{\otimes(j-1)}\|=\|w\|^{j-1}$ proves the claim.

The exact Taylor polynomial of the same chosen balanced mask is compared to
$$f(\mathbf1)t^k-\tfrac12\lambda_k(R+2L_0)t^{k-2}
+\sum_{j=3}^k b_{k,j}(R+2L_0)^{j/2}t^{k-j}.$$
For odd powers the program rounds the square root upwards using integer arithmetic. It translates the difference polynomial by $t=q_0+r/15+y$. Strictly positive constant and nonnegative higher coefficients prove the bound at every $q\ge q_0$. All degrees through four certify by $q=2$. Degree five certifies by $q=4$. For $q=2,3$ a larger $L_0\in\{1,2,3\}$ suffices. Below it the only possible exceptional coordinates $d_i$ are $-1,2$, each contributing one to $L$. Their positions and the remaining binary entries are exhaustively enumerated. The verifier uses exact first and second multiaffine differences to evaluate them. It checks 1,724,790 allocations at $q=2$ and 75,075 at $q=3$.

## A sharper determinant bound at degree six

Form a signed six-row fundamental cycle matrix $B$ from a spanning tree of Petersen. The separate verifier checks every six-column minor, directly, against connectivity after deleting those six edges. Cauchy–Binet thus gives $f_6(x)=\det(B\,\mathrm{diag}(x)B^T)$ with $\det(BB^T)=2000$. Put $M=BB^T$ and $Z=M^{-1/2}B\,\mathrm{diag}(z)B^TM^{-1/2}$. For the six eigenvalues $\eta_i$ of $Z$,

$$f_6(t\mathbf1+z)=2000\prod_i(t+\eta_i).$$

Comparison at orders one and two in $z$ gives $\sum_i\eta_i=0$ and $\sum_i\eta_i^2=-z^THz/2000\ge\|z\|^2/10$. The quantities $y_i=t+\eta_i$ are nonnegative because the original length matrix is positive semidefinite.

For six nonnegative values with mean $t$ and squared deviation $30s^2$, their product is at most $(t+5s)(t-s)^5$. Indeed $0\le s\le t$ by nonnegativity. The cases $s=0,t$ follow directly. For $0<s<t$ a positive configuration with this product exists, while every boundary product is zero. At a positive maximum, the independent constraints on sum and squared sum give $1/y_i=\alpha+\beta y_i$ by Lagrange multipliers. Hence there are two distinct values $a<b$ and $\beta=-1/(ab)$. If the larger value occurred twice, varying those two coordinates in opposite directions is a tangent vector on the constrained surface. The quadratic form of the constrained logarithmic Hessian on that vector is $2(1/(ab)-1/b^2)>0$, contradicting maximality. One value is therefore $t+5s$ and five are $t-s$.

The product decreases in $s$ on $[0,t]$. For unbalanced $x$, $s\ge\sqrt{(R+2)/300}$. Taking an exact rational lower approximation to this square root gives an upper bound on $f_6$. The witness polynomial minus this upper bound, translated by $t=1+r/15+y$, has positive constant and nonnegative coefficients. This certifies the comparison for all $q\ge1$.

## Replay

Run the three commands with Python 3.10 or newer. Only the standard library is used.

    python determinant.py
    python radial.py
    python near.py

The determinant checker tests all 5,005 minors. The radial checker prints the curvature bounds, residue-by-residue scale thresholds and witness masks. The last checker reports how many near-balanced designs remain after radial exclusion and their smallest measured degree-five deficit. The fixed nonnegative orthant and independent identical link failures are essential assumptions.
