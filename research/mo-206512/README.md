# Explicit finite-element constants from overlapping domain patches

The MathOverflow question asks for a computable constant in Morrey's higher-order Poincaré inequality. An engineer can use the bound below to check whether a computed Neumann eigenvalue could be the first positive eigenvalue of a specified geometry. The same constant supplies the domain-dependent term in the Bramble–Hilbert argument. The source gives no geometry, discretization or reported eigenvalue for its proposed counterexample. [MathOverflow 206512](https://mathoverflow.net/questions/206512)

The higher-order reduction by iterating the first-order Poincaré estimate is classical. Dupont and Scott gave constructive averaged-Taylor polynomial bounds on star-shaped domains. Quantitative Poincaré estimates on Lipschitz domains also predate this work. The calculation here uses a supplied finite chart cover and its pairwise overlap measures. In the Hilbert case it uses a sharper centered-overlap estimate and weighted paths to assemble a rational certificate on unions of boxes. [Arnold, §4.6](https://www-users.cse.umn.edu/~arnold/8445.f11/notes.pdf) · [Dupont and Scott](https://doi.org/10.1090/S0025-5718-1980-0559195-7) · [On the Poincaré inequality](https://doi.org/10.1515/ans-2012-0413)

## From a strongly Lipschitz domain to computable patch data

Let $G\subset\mathbb R^n$ be a nonempty bounded connected open set whose boundary is locally a Lipschitz graph, with $G$ locally on one side of the graph. At a boundary point, choose orthonormal coordinates in which the graph is $x_n=g(x')$ with $g(0)=0$. Shrink the horizontal box about zero until $|g|<a/4$, where $a>0$ is a vertical chart radius. A collar patch is the image of that box times $(0,a/2)$ under

$$
\Phi(x',t)=b+O(x',g(x')+t).
$$

Here $O$ is orthogonal and $b$ is the boundary point. This patch lies in $G$ and contains the part of $G$ in a sufficiently small open neighborhood of $b$. Finitely many such neighborhoods cover the compact boundary. The part of $G$ outside their union is relatively closed and stays away from the boundary, so it is compact and can be covered by finitely many boxes inside $G$. Ordinary boxes have $g=0$. This produces a finite open cover $G=\bigcup_i U_i$ of chart patches. Its positive-volume overlap graph is connected. Otherwise the two unions of patches from distinct graph components would disconnect $G$, since every nonempty intersection of open patches has positive volume.

Each chart and inverse is Lipschitz. The vertical shear preserves Lebesgue measure by Fubini, or by its almost-everywhere triangular derivative with unit determinant. Translation and orthogonal maps preserve measure. Consequently the volume $v_i$ equals the product of the side lengths $\ell_{ij}$. The derivative of the chart in Euclidean norm has operator norm at most $1+L_i$, where $L_i$ is the Lipschitz constant of $g_i$. The bi-Lipschitz Sobolev chain rule then applies to pullback of $W^{1,p}$ functions, including the $p=\infty$ estimate through essentially bounded weak derivatives. Higher derivatives are treated on $G$ itself in the iteration below. [Hajłasz, *Non-linear elliptic partial differential equations*](https://sites.pitt.edu/~hajlasz/Notatki/Cortona%20Lectures.pdf)

Denote by $\mathcal E_p(u;U)$ the $\ell^p$ norm of the $n$ coordinate $L^p(U)$ norms of $\partial_j u$. Use the maximum of the component norms at $p=\infty$. In a rectangular box $Q$, average successively over each coordinate. The one-dimensional fundamental theorem on lines gives $\|v-A_jv\|_{L^p(Q)}\le \ell_j\|\partial_jv\|_{L^p(Q)}$, because on each line the supremum of $|v-A_jv|$ is bounded by the integral of $|\partial_jv|$. The averaging operators are contractions by Jensen, so telescoping their product bounds the mean-zero part by $\sum_j\ell_j\|\partial_jv\|_{L^p(Q)}$. Since each chart-coordinate derivative is bounded by $(1+L_i)|\nabla u|_2$ and $|\nabla u|_2\le \sqrt n\max_j|\partial_j u|$, one may take

$$
P_i=\sqrt n(1+L_i)\sum_j\ell_{ij},\qquad
\|u-u_{U_i}\|_{L^p(U_i)}\le P_i\mathcal E_p(u;U_i).
$$

The constants below require any positive lower bounds $w_{ij}\le |U_i\cap U_j|$ along a spanning tree. For explicit Lipschitz charts, a closed box certified to lie inside the open intersection gives such a lower bound. A tree can use only these certified edges. The formulas remain valid when replacing patch volumes or local constants by upper bounds, provided the actual overlaps have the supplied lower bounds.

## Domain constant for every Sobolev order

For $p\in[1,\infty]$ use $1/p=0$ at $\infty$. On a tree edge, averaging $u-u_{U_i}$ and $u-u_{U_j}$ over the overlap gives

$$
|u_{U_i}-u_{U_j}| \le \frac{P_i+P_j}{w_{ij}^{1/p}}\mathcal E_p(u;G).
$$

Fix a root patch. Let $D_i$ be the sum of the edge coefficients on the path from $i$ to the root, and let $B_i=P_i+v_i^{1/p}D_i$. The triangle inequality on each patch and the union bound for the nonnegative integrals give $\|u-u_{U_{\rm root}}\|_{L^p(G)}\le \|(B_i)\|_{\ell^p}\mathcal E_p(u;G)$. Centering by the global mean costs at most a factor of two by Hölder. Thus $P=2\|(B_i)\|_{\ell^p}$ is an explicit first-order mean-zero constant. One can take a tree of shortest paths for these nonnegative weights.

Let $u\in W^{m,p}(G)$ and assume $\int_G D^\alpha u=0$ for every $|\alpha|<m$. Apply the first-order inequality to each $D^\alpha u$ with $|\alpha|=j$. With the standard seminorm over distinct multiindices, each term of order $j+1$ appears at most $n$ times. Therefore

$$
|u|_{W^{j,p}(G)}\le (n^{1/p}P)^{m-j}|u|_{W^{m,p}(G)},\qquad 0\le j\le m.
$$

For the diameter-bound form in the source, any positive certified lower bound $D_0\le\operatorname{diam}G$ gives a constant $C=\max(1,n^{1/p}P/D_0)^m$ that works for every $j$ and every upper bound $R\ge\operatorname{diam}G$. The distance between two distinct points in any one patch supplies $D_0$. If $R$ and $j$ are fixed, the displayed estimate gives the more direct factor $(n^{1/p}P/R)^{m-j}$ in front of $R^{m-j}$. The $p=\infty$ version uses maxima, so there is no derivative multiplicity factor. For polynomial approximation, subtract the unique polynomial of degree at most $m-1$ with the same derivative means up to order $m-1$. Its coefficients are computed from the top degree down, since at degree $j$ differentiating $x^\alpha/\alpha!$ for $|\alpha|=j$ gives a diagonal system. The top-order derivatives are unchanged by this subtraction. This supplies the polynomial needed for the usual Bramble–Hilbert argument.

## A sharper certificate for $p=2$

For each patch write $m_i=u_{U_i}$ and $E_i=\int_{U_i}(u-m_i)^2$. Let $E=U_i\cap U_j$ have positive volume $w$, let $m_E=u_E$, and let $v_i=|U_i|$. On $U_i$, centering the indicator of $E$ gives

$$
m_E-m_i=\int_{U_i}(u-m_i)(\mathbf1_E/w-1/v_i),\qquad
\int_{U_i}(\mathbf1_E/w-1/v_i)^2=1/w-1/v_i.
$$

The Cauchy–Schwarz inequality on each patch and then on the two terms gives the edge bound

$$
(m_i-m_j)^2\le r_{ij}(E_i+E_j),\qquad r_{ij}=2/w-1/v_i-1/v_j.
$$

Delete duplicate patches up to measure-zero differences before assigning edge weights. The resulting positive edge resistances can be calculated exactly for rational boxes. For a path from $i$ to $j$, telescoping and weighted Cauchy–Schwarz give

$$
(m_i-m_j)^2 \le \left(\sum_{e\in\mathrm{path}}r_e\right)
                  \sum_{(k,l)\in\mathrm{path}}(E_k+E_l).
$$

Let $V=\sum_i v_i$ and $\bar m=\sum_i v_i m_i/V$. The global mean minimizes the unweighted quadratic error on $G$. Using $\bar m$ as a competitor and the fact that the patches cover $G$ gives

$$
\int_G(u-u_G)^2\le\sum_i E_i+\frac1V\sum_{i<j}v_iv_j(m_i-m_j)^2.
$$

Choose a shortest resistance path for each pair and substitute its bound into the finite sum. Write $a_i$ for the resulting coefficient of $E_i$. For an ordinary box of longest side $\ell_i$, the exact first positive Neumann eigenvalue is $\pi^2/\ell_i^2$ by separation of variables. It gives $E_i\le \ell_i^2\int_{U_i}|\nabla u|^2/\pi^2$. Therefore a computable bound on the global Poincaré constant is

$$
P_2^2\le \frac1{\pi^2}\operatorname*{ess\,sup}_{x\in G}
                 \sum_{i:x\in U_i}a_i\ell_i^2.
$$

For rational axis-aligned boxes, partition space along their endpoints. The sum is constant on the resulting open cells and the omitted faces have measure zero. The supremum of the rational weights is exact. The Rayleigh minimum over mean-zero functions gives the reciprocal of this bound as a lower bound on the first positive Neumann eigenvalue. For chart patches use independently validated local $P_i^2$ and an upper bound on weighted overlap occupancy.

## Reproducible eigenvalue checks

Run `python benchmark/patch_certificate.py`. The code uses exact rational arithmetic for volumes, shortest paths, weighted occupancy and the eigenvalue enclosures. It rounds the displayed endpoints outward. The lower endpoints use $3.14159<\pi$, checked by alternating arctangent sums in Machin's formula.

| Domain | Certified lower bound | Trial-function upper bound |
| --- | ---: | ---: |
| L-shaped union of two $2\times1$ boxes | $\pi^2/16$ | $12/5$ |
| Unit rooms joined by a neck of width $1/2$ | $0.12586084$ | $0.92307693$ |
| Width $1/10$ | $0.02460732$ | $0.19672132$ |
| Width $1/50$ | $0.00489947$ | $0.03986711$ |
| Width $1/250$ | $0.00097902$ | $0.00799468$ |

The L-shape is $(0,2)\times(0,1)\;\cup\;(0,1)\times(0,2)$, and the trial function for the upper bound is $u=x-y$. Its mean vanishes by symmetry, its squared norm is $5/2$, and its Dirichlet energy is $6$. The dumbbell consists of unit squares at $0<x<1$ and $2<x<3$, with a rectangular neck centered at $y=1/2$ spanning $3/4<x<9/4$. Its trial function is $-1$ on the left room, $+1$ on the right room and linear in $x$ across the gap. By symmetry it has zero mean, squared norm $2+\varepsilon/3$ and energy $4\varepsilon$ for neck width $\varepsilon$.

The two overlap edges each have resistance $r=22/(3\varepsilon)-1$. The local variance multipliers are $1+r$ on each room and $1+2r$ on the neck. The weighted occupancy maximum occurs in either overlap and equals $1+r+\frac94(1+2r)=(484/\varepsilon-27)/12$. This yields the two-sided bound $12\pi^2/(484/\varepsilon-27)\le\lambda_1\le4\varepsilon/(2+\varepsilon/3)$. Both endpoints have order $\varepsilon$ as $\varepsilon\to0$. The diameter stays between fixed positive constants, so the geometry dependence in the source's estimate is necessary already at first order.

For example, these checks exclude $0.60$ as the first positive Neumann eigenvalue of the specified L-shape, and prove the first positive eigenvalue of the width-$1/50$ dumbbell is smaller than that of the L-shape. They concern the continuum Neumann Laplacian with precisely the specified domains. The separate, unspecified computation in the source could involve different eigenvalue indices, boundary conditions, or an operator other than the Laplacian.

## Lean verification

The [formal statement](formal/statements/mo-206512.lean) defines the Lipschitz boundary charts, certified overlap bounds, weak derivatives and the claimed constant for every Sobolev order. Its body has the project's statement-only placeholder. The proof above establishes the analytic chart and measure steps. The [Lean companion](formal/PatchAlgebra.lean) independently verifies the two-patch inequality from the centered estimates, weighted path bound, weighted variance identity and iteration of the first-order inequality. Run `bash formal/check.sh /path/to/pinned-lake-project` with the pinned Lean toolchain on `PATH` to replay both files.
