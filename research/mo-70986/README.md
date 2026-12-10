# Point-source free boundary on a finite-difference grid

[The MathOverflow question](https://mathoverflow.net/questions/70986) asks how to initialize a finite-difference solution of $\Delta u=1-\delta_0$ on an unknown planar region with $u=|\nabla u|=0$ on its boundary. Its comments identify the radially symmetric solution and explain that the numerical motivation is a multiphase problem. Here the one-phase problem becomes an obstacle calculation on a fixed Cartesian grid. The same certificate handles the active sets in a symmetric signed two-phase example.

One interpretation is an ideal porous sheet with a unit point injection, uniform withdrawal per unit area where pressure is positive, and an inactive exterior at zero pressure. The contact condition is zero pressure and zero normal flux at the front. This benchmark uses that model and a uniform permeability scale. All numerical inputs in the benchmark come from this ideal model. Field measurements and calibrated constitutive data serve a separate role when choosing the parameters for a specific material.

## Continuum solution and the source row

Extend $u$ by zero off the positive region. Integrating the interior equation using the zero normal flux fixes the area at $1$. The radial solution is supported in the disk of radius $R=\pi^{-1/2}$ and is
$$u(r)=\frac{r^2-R^2}{4}-\frac{1}{2\pi}\log(r/R),\qquad 0<r<R.$$
Its distributional Laplacian is $1_{\{r<R\}}-\delta_0$. The quadratic term supplies the constant on the disk and the logarithm supplies the unit point-source term. Both the profile and its radial slope vanish at $R$, so extending by zero adds no interfacial source. The finite-difference grid is fixed. There is no need to rotate a stencil or solve at a node by evaluating the singular logarithm.

On a grid of spacing $h$, let $A=4I-\mathrm{adjacency}$ be the dimensionless five-point operator with the exterior Dirichlet values set to zero. For the positive branch let $m_i$ be the injected mass assigned to cell $i$, equal to $1$ at the origin and $0$ elsewhere, and use $f_i=m_i-h^2$. The complementarity equations are
$$
u\ge0,\qquad Au\ge f,\qquad u_i((Au)_i-f_i)=0.
$$
At the source the finite row is $4u_0=\sum_{j\sim0}u_j+1-h^2$. If sampling the analytic solution gives estimates on the four neighbors, this formula gives a finite value for the source cell. The implementation can instead start from the source node alone and solve its principal equation, giving $(1-h^2)/4$ as the first value. A radial profile is therefore an optional initial estimate. The calculation preserves the unit mass in either case.

The positive-branch calculation is the discrete obstacle formulation related to the point-source divisible sandpile. Levine and Peres already proved convergence of its occupied volume to a Euclidean ball with a bounded lattice-unit radius error. At mesh scale $h$ this is an $O(h)$ geometric statement. The calculation here certifies the actual finite-grid support, checks whether the box truncates it, and gives a finite value-error enclosure. In the checked cases, the strict inactive margins exclude saturated sites with zero odometer, so the active sites are precisely the saturated sites. [Levine and Peres, Section 3](https://arxiv.org/abs/0704.0688).

## Finite active-set certificate

For a candidate active set $S$, solve the principal equations $A_{SS}u_S=f_S$ and set $u=0$ outside $S$. The Dirichlet operator and its principal submatrices are symmetric positive definite. Their quadratic forms are sums of squared differences over the grid edges, including the edges to zero boundary values. A zero form would force every grid value to agree with the boundary. The box obstacle solution is the unique minimizer of $\frac12 u^\mathsf{T}Au-f^\mathsf{T}u$ subject to $u\ge0$, with the displayed complementarity equations as its optimality conditions.

The numerical search grows $S$ from the source. At an inactive node with $(Au)_i<f_i$, add the node to the active set and solve again. For an exact inner solve, extending the old $u$ by zero onto the added nodes gives a lower solution for the new principal system. The inverse positivity of the Dirichlet operator implies monotone increase and strict positivity at the added nodes. Thus the exact growing iteration stops after at most the number of nodes. The implementation proposes an active set using floating-point sparse solves, then rechecks it with exact arithmetic independently of solver status.

Let $\widehat u$ be that approximate principal solution, with entries rounded to integer multiples of $2^{-52}$. Set $\epsilon=\|A_{SS}\widehat u_S-f_S\|_\infty$ using exact rational residuals. If the box limits are $-N,\ldots,N$ in grid units, use $b_i=(N^2-x_i^2)/2$ on $S$ and zero off $S$. Applying $A$ to the polynomial gives $1$. Dropping nonnegative values at eliminated neighbors can only increase its response at active nodes, so $A_{SS}b_S\ge1$. The discrete maximum principle gives
$$|u_i-\widehat u_i|\le\epsilon b_i.$$
For example, divide an error component by its positive barrier value and take a maximizing node. At that node the sign-adjusted residual is at least the weighted error times the positive barrier response. Apply the same argument to either error sign.

Certify $u_i>0$ for $i\in S$ by $\widehat u_i>\epsilon b_i$. Certify each inactive inequality by requiring
$$
(A\widehat u)_i-f_i\ge\epsilon\sum_{j\sim i,\ j\in S}b_j.
$$
These conditions certify the support and identify the exact box solution, even if the discrepancies in the floating-point linear system are tiny. Check the same inactive inequality on outside nodes touching the box support. If they pass, zero extension is the compactly supported infinite-grid obstacle solution. The remaining outside nodes have no nonzero neighbors or forcing. Any two compactly supported solutions would be box solutions in a larger box and hence coincide. If the outside inequalities fail with a certified negative margin, the computed solution is valid for its specified finite box only.

For the signed example the objective adds $h^2\sum_i|u_i|$ to the unconstrained quadratic source energy. With positive and negative active sets the right-hand sides are $m_i-h^2$ and $m_i+h^2$, respectively. At zero nodes the correct interval is $m_i-(Au)_i\in[-h^2,h^2]$. The same absolute principal residual bound certifies both signs and both sides of this interval. The demonstration uses opposite unit sources at $x=\pm3/16$. It solves on the positive half-box and reflects antisymmetrically. The audit independently checks the full-grid equations, including the symmetry line and the omitted ring. This is a signed two-phase obstacle example. A more general multiphase interpretation can require a different variational model. [Finite differences for the two-phase obstacle problem](https://arxiv.org/abs/1407.0781), [multiphase quadrature domains](https://arxiv.org/abs/1511.02779).

## Reproduction and box-size check

Run `python obstacle.py --fine` and `python obstacle.py --signed` with NumPy and SciPy. The radial bounds below concern the union of square grid cells centered at certified active nodes. They come from exact squared Euclidean distances to the corners of active squares and the nearest points of inactive squares. The table rounds the inner radii downward and outer radii upward. The annulus comparison uses $0.16\le r\le0.48$ to exclude the singular source.

| Grid spacing | Box halfwidth | Active sites | Inner radius bound | Outer radius bound | Max annular discrepancy |
|---|---:|---:|---:|---:|---:|
| $1/16$ | $0.75$ | 241 | 0.517279 | 0.581285 | $1.812\cdot10^{-3}$ |
| $1/32$ | $0.75$ | 981 | 0.534456 | 0.574950 | $4.363\cdot10^{-4}$ |
| $1/64$ | $0.75$ | 4,009 | 0.548546 | 0.568223 | $1.194\cdot10^{-4}$ |
| $1/96$ | $0.75$ | 9,101 | 0.553799 | 0.567924 | $5.802\cdot10^{-5}$ |
| $1/64$ | $0.50$ | 3,609 | 0.492187 | 0.565207 | $1.784\cdot10^{-3}$ |
| $1/64$ | $1.00$ | 4,009 | 0.548546 | 0.568223 | $1.194\cdot10^{-4}$ |

The continuum radius is approximately $0.564190$. For example, the exact squared grid footprint bounds in the $h=1/64$, halfwidth $0.75$ box are $2465/8192$ and $2645/8192$. The annular comparisons are numerical evaluations against the exact continuous formula. The distinct discrete solve error at $h=1/96$ is certified below $2.4\cdot10^{-12}$. At $h=1/64$ the $0.75$ and $1.00$ boxes give the same certified active set and values within their separate rational enclosures. The $0.50$ box has certified inequalities in its interior, but fails the omitted-ring test by more than $0.00115$ in a dimensionless row. The flux into the imposed zero boundary is between $0.11261487776$ and $0.11261487785$ of the unit injection, by the sum of the exact componentwise barrier enclosures. That is a truncation effect even though the sparse solve is accurate. With the larger box the positive set stays away from its boundary and this flux is identically zero.

The signed example yields 133, 564, and 2,333 certified sites per phase at $h=1/16$, $1/32$, and $1/64$ respectively. It verifies both inactive walls and a valid infinite-grid extension at each mesh size.

## A smaller certified box for anisotropic permeability

The same point-source model with a constant permeability tensor $K=\operatorname{diag}(4,1)$ uses
$$
\nabla\cdot(K\nabla u)=1-\delta_0
$$
on the positive region. In the stretched coordinates $X=x/2,\ Y=y$, the operator is the Laplacian. The source weight is $1/2$ in these coordinates because the coordinate transformation has Jacobian $2$. Thus, for $\rho=\sqrt{X^2+Y^2}<R_K=1/\sqrt{2\pi}$, the positive profile is
$$
u(x,y)=\frac{\rho^2-R_K^2}{4}-\frac{1}{4\pi}\log(\rho/R_K).
$$
The physical semiaxes are $2R_K$ and $R_K$, approximately $0.79788456$ and $0.39894228$. This estimate suggests extending the box farther along the high-permeability axis rather than enlarging all directions equally.

Use edge weights $4$ horizontally and $1$ vertically, so the diagonal of the dimensionless five-point operator is $10$. Use the same discrete point-source mass and the weighted barrier $b_i=(N_x^2-x_i^2)/8$, with $N_x$ the horizontal box halfwidth in grid units.

Run `python obstacle.py --anisotropic` at spacing $h=1/64$.

| Box halfwidths | Unknowns | Active nodes | Certified compact support after zero extension |
|---|---:|---:|---|
| $(7/8,1/2)$ | 6,993 | 4,015 | Yes |
| $(7/8,7/8)$ | 12,321 | 4,015 | Yes |
| $(3/4,3/4)$ | 9,025 | 3,937 | No |

The rectangle and wide square have identical certified active sets and value enclosures consistent on their support. Their grid footprints extend exactly $101/128$ horizontally and $51/128$ vertically. The certified absolute discrete solve error is below $7.84\cdot10^{-13}$. The maximum discrepancy from the continuum profile on $0.12\le\rho\le0.35$ is $1.401\cdot10^{-4}$. The rectangle uses **43.24% fewer unknowns** than the wide square without changing the discrete solution. The smaller square uses more unknowns than the rectangle and still spills $[0.02303580335,0.02303580337]$ units of the unit injection at its boundary. Its omitted-wall slack is certified below $-7.74\cdot10^{-4}$.

The ellipse calculation guides the numerical boundary selection for the ideal tensor model. The anisotropy ratio and footprint for a particular material would need independent transport measurements.

The project-format Lean pair in [formal](formal/README.md) isolates the finite-dimensional one-phase certificate and uniqueness argument. The grid-specific barrier and source scaling, continuum solution, and rational numerical replay are explicit in this note and the accompanying code.
