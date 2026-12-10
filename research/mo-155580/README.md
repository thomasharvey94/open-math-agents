# Certified temperature brackets for steady phase-change cooling

A cooling simulation can have a well-defined discrete solution even when a slope-based iteration oscillates. The method below uses scalar monotone inversions to produce lower and upper temperature fields, so their measured gap gives a stopping test. It addresses the steady equation with temperature-dependent conductivity and a sharply rising enthalpy in the mushy zone. [MathOverflow 155580](https://mathoverflow.net/questions/155580)

Conservative enthalpy formulations and nonlinear solver difficulties near phase transitions are established in the numerical literature. Monotone nonlinear Jacobi and Gauss–Seidel methods also predate this work. The calculation here gives a direct comparison and certified temperature bracket for the source's particular steady equation, after a change of enthalpy variable. [Tubini et al., 2021](https://doi.org/10.5194/tc-15-2541-2021) · [Kwok and Tchelepi, convergence of implicit monotone schemes](https://doi.org/10.1137/070703922)

## Conservative form and boundary data

Write $w=\rho u$ for the prescribed mass-flux field. Assume $\operatorname{div}w=0$, $\lambda(T)>0$ and that $h$ is increasing. Set $H'(T)=h'(T)/\lambda(T)$, choosing any additive constant. For smooth temperatures the chain rule gives

$$
\lambda(T)\Delta T+\operatorname{div}(w h(T))=0
\quad\Longleftrightarrow\quad
-\Delta T+\operatorname{div}(q H(T))=0,\qquad q=-w.
$$

The sign of $q$ follows from the plus sign on the original transport term. If the input PDE is already written as $-\lambda(T)\Delta T+\operatorname{div}(w h(T))=0$, then $q=w$. The transformation applies to the source's nondivergence diffusion $\lambda(T)\Delta T$. Replacing that term by $\operatorname{div}(\lambda(T)\nabla T)$ changes the equation and requires its own discretization. For a prescribed nonzero $\operatorname{div}w$, the same algebra leaves the extra reaction $(H(T)-h(T)/\lambda(T))\operatorname{div}w$ in the transformed residual. The comparison below is for the divergence-free case. Phase-dependent density and velocity may need a coupled model.

Use two-point diffusion on an orthogonal finite-volume grid and upwind the transformed enthalpy. For two neighboring cells $i,j$, write $d_{ij}=d_{ji}\ge0$ for the diffusion coefficient and $a_{ij}\ge0$ for the positive outward flux from $i$ to $j$. Their shared outward contribution to cell $i$ is

$$
\phi_{ij}(T)=d_{ij}(T_i-T_j)+a_{ij}H(T_i)-a_{ji}H(T_j).
$$

The same face contributes its negative to cell $j$. A prescribed Dirichlet face supplies $d_{i,b}(T_i-T_b)$ for diffusion, $H(T_b)$ for advection at inflow and $H(T_i)$ at outflow. A homogeneous Neumann wall with no through-flow contributes zero. In the discretization, require zero sum of prescribed mass flux over the faces of each cell, including boundary faces. Assume every diffusion-connected component has a positive Dirichlet diffusion coefficient at some cell. These conditions apply to a connected orthogonal cuboid grid with at least one Dirichlet boundary face and homogeneous insulating walls elsewhere.

## Comparison, existence, and a stopping criterion

Let $R_i(T)$ be the net outward flux in cell $i$, including all boundary terms. Suppose $R(X)\le R(Y)$ componentwise and set $S=\{i:X_i>Y_i\}$. Sum $R_i(X)-R_i(Y)$ over $S$. Interior faces within $S$ cancel. Across a face from $i\in S$ to $j\notin S$, the difference is nonnegative, since $X_i-Y_i>0$, $X_j-Y_j\le0$ and $H$ is nondecreasing. It is strictly positive on a positive diffusion face. Dirichlet diffusion differences in $S$ are positive wherever the corresponding coefficient is positive. Inflow data cancel and outflow differences are nonnegative. If $S$ is nonempty, the anchored diffusion assumption supplies either a strictly positive cross-face contribution or a strictly positive Dirichlet term. The sum would then be positive, contradicting $R(X)\le R(Y)$. Thus $X\le Y$.

With old neighbor temperatures given, each Jacobi update solves a scalar equation of the form

$$
 d_i T_i^{\rm new}+a_i H(T_i^{\rm new})=r_i(T^{\rm old}),
$$

where $d_i>0$, $a_i\ge0$ and the right side is nondecreasing in every old temperature. This scalar map is a continuous increasing bijection if $H$ is continuous and nondecreasing. A bracket for the scalar solve can be found by comparing at zero and at $(r_i-a_i H(0))/d_i$. Bisection then needs no evaluation of the steepest derivative.

For a cooling calculation with prescribed boundary temperatures and insulating walls, take the initial lower and upper fields to be the minimum and maximum temperatures in the prescribed data. If every cell and boundary had either one of those temperatures, face balance would give zero residual. Inserting the actual boundary temperatures makes the residual nonpositive at the lower field and nonnegative at the upper field. More generally, any subsolution and supersolution with these residual signs work. Repeated Jacobi sweeps increase the lower field and decrease the upper field. They remain ordered by monotonicity. Each sequence therefore converges, and continuity shows that both limits solve the same discrete residual equation. The comparison principle makes the solution unique, so the two sequences converge to it.

The largest componentwise difference between the two iterates bounds the error everywhere on the finite grid. One may round the lower scalar inversions down and the upper inversions up, then retain previous bounds whenever these are tighter. This preserves the enclosure with finite arithmetic. Rounding can limit the achievable width, which the code detects against a specified iteration limit.

## Why a relaxation rule can stall

The one-cell residual $r(x)=x+3\max(-1,\min(x,1))$ has a unique root at zero. Its slope is one outside the phase interval and four inside it. Undamped Newton takes $3$ to $-3$ and $-3$ back to $3$, where both derivatives are ordinary derivatives. A smooth increasing transition that agrees with this residual for $|x|\ge1$ gives the same cycle. Thus increasing enthalpy alone cannot guarantee convergence of this linearization. In addition, small updates can reflect small relaxation parameters. For example, the residual $r(x)=x$ and dampings $2^{-k-2}$ give strictly decreasing steps from $x_0=1$ while every iterate stays at least $1/2$.

In the source's Taylor formula the offset is $h(T_k)-h'(T_k)T_k$. If the entire offset moves to the other side of the equation, both of its terms change sign. Solving a linearization $A(T_k)T_*=b(T_k)$ means solving for $T_*$ before damping towards it. The question does not provide the implementation, so the observed failures cannot be assigned to either notation issue. An anchored secant changes the derivative sampled by the iteration, which can suppress repeated crossings of a stiff transition. Its step size alone provides no temperature or residual certificate.

## Cooling slab with an independent reference

Use $0\le x\le1$, $T(0)=1$, $T(1)=0$, unit positive transformed advection and $H(T)=T+99\max(0,\min(T-0.49,0.02))$. This is a nondimensional test with a 100-fold slope increase in the mushy interval. The continuum flux $J=-T'+H(T)$ is constant, and the exact implicit reference is

$$
 1=\int_0^1\frac{dT}{J-H(T)},\qquad J>H(1).
$$

The integral is a sum of elementary logarithms on the three affine segments. It decreases strictly from infinity to zero as $J$ increases from $H(1)$ to infinity. Solving for $J$ and evaluating the same integral on subintervals gives the reference profile without the finite-volume solver.

For each finite-volume interval of length $d$, the cell-center flux relation is $T_i+dH(T_i)=T_{i+1}+dJ$. Starting at the cold right boundary, the code inverts these scalar maps exactly over the rationals and brackets $J$ against the hot left boundary. The finite-volume boundary distances are half the mesh spacing. The backwards profile is increasing in $J$, and each scalar inverse is 1-Lipschitz. An exact flux bracket therefore gives temperature brackets at every center. The Jacobi iteration is checked independently against these brackets on the 16-cell grid.

| Cells | Absolute flux difference from continuum reference | Maximum center difference from continuum reference | Exact discrete bracket width at most |
| ---: | ---: | ---: | ---: |
| 16 | $3.281\times10^{-2}$ | $1.844\times10^{-2}$ | $5.515\times10^{-13}$ |
| 32 | $1.880\times10^{-2}$ | $1.289\times10^{-2}$ | $5.142\times10^{-13}$ |
| 64 | $1.104\times10^{-2}$ | $8.468\times10^{-3}$ | $5.308\times10^{-13}$ |
| 128 | $5.280\times10^{-3}$ | $3.967\times10^{-3}$ | $5.287\times10^{-13}$ |

The continuum flux is approximately $3.3586320001$. The bracketed Jacobi solve reached width below $10^{-7}$ in 793 sweeps on 16 cells and enclosed the entire independent discrete shooting bracket. The exact widths certify the discrete solver error. The continuum differences are numerical comparisons to the high-precision analytic first integral and quantify the much larger mesh error in this example. Run `python benchmark/cooling_slab.py` to reproduce the calculations.

## Lean verification

The [formal statement](formal/statements/mo-155580.lean) defines the conservative residual on a finite cell graph. The [proof](formal/proofs/mo-155580.lean) verifies the cut comparison, uniqueness, construction of the monotone update and convergence of both brackets. The [transformation lemmas](formal/Transformation.lean) express the continuum chain rule along coordinate lines and the exact Newton cycle. Run `bash formal/check.sh /path/to/pinned-lake-project` with the pinned Lean toolchain on `PATH` to replay these files.
