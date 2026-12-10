# Smooth finite differences across a heating interface

The [MathOverflow question](https://mathoverflow.net/questions/382931) asks how to match the normal derivative at $x=1$ for the elliptic equation $Lu+(x-1)^+=0$ on $[0,2]^2$. Its [Math Stack Exchange cross-post](https://math.stackexchange.com/questions/4011384/smoothly-connecting-pdes-with-finite-differences) already identifies the loss of the third derivative for a constant-coefficient model and suggests an interface stencil that cancels its contribution. The lift below keeps the original matrix, so it also keeps the original matrix solver and stability hypotheses. The formulas below give the third and fourth normal jumps for smooth variable coefficients, a correction that preserves the discrete matrix, and an exact-arithmetic test of value and flux error. This is a flat-interface instance of the correction principle used in [LeVeque and Li's immersed interface method](https://doi.org/10.1137/0731054).

## What should match

Write $t=x-1$ and
$$L=apartial_{xx}+2bpartial_{xy}+cpartial_{yy}+dpartial_x+epartial_y+f.$$
Use the *same* coefficient traces on both sides. Assume the coefficients have continuous derivatives through order two near the open interface, $a>0$, and the two restrictions admit one-sided $C^4$ extensions there. For the regularity assertion implicit in the question, a global $C^2$ solution has matching $u$, $u_x$ and $u_{xx}$. Alternatively, if solving two separate classical equations, match both $u$ and $u_x$. Tangential differentiation of these two trace equalities matches their tangential jets. Taking the difference of the un-differentiated equations along the interface then gives $a[u_{xx}]=0$. This recovers all second-order matching. Square brackets mean right trace minus left trace.

The need to match $u_x$ can be checked independently of numerical accuracy. In the model $L=Delta$, with $u$ continuous, the distributional Laplacian of a piecewise classical solution has a singular term $[u_x]delta_{x=1}$. The hinge forcing is a function, so there is no such source. The same argument uses the normal flux for a divergence-form problem. In a nondivergence problem with smooth coefficients and a continuous split solution, it is $a[u_x]delta_{x=1}$. Prescribing only value-matching allows a spurious solution: $w=(1-|x-1|)sin(pi y/2)$ with the linear factor replaced on each side by $sinh(pi(1-|x-1|)/2)$ is harmonic on the two sides, has zero outer Dirichlet data, and has a nonzero normal slope jump. Adding a multiple of $w$ preserves both split equations and all prescribed outer values.

The interface in the question is straight and intersects the outer boundary. The trace derivation concerns $0<y<2$. Uniform error estimates up to the endpoints need the stated piecewise smoothness or suitable boundary compatibility. If the coefficients jump, or if the model includes an interfacial source, the relevant transmission conditions have to be obtained from that model.

## Differentiated traces and correction

At $x=1$, define $J=[u_{xxx}]$ and $K=[u_{xxxx}]$. Differentiating once and twice in $x$ on the open sides and taking jumps gives
$$
J=-1/a,qquad K=-((2a_x+d)J+2b,partial_yJ)/a.
$$
For the first derivative, the only surviving term from $L u$ is $aJ$ and the source derivative jump is $1$. For the second derivative, the surviving terms are $aK$, $2a_xJ$, $dJ$, and $2bpartial_yJ$. In particular a constant-coefficient Laplacian has $J=-1$ and $K=0$. A general centered first difference of the exact $u$ across the kink is still second order if the one-sided third derivatives are bounded, because $u_{xx}$ is continuous. The standard centered second difference at the interface instead contains the term $Jh/6$. Equality of the two low-order one-sided *numerical slopes* is therefore the wrong equation. Even for smooth $u$, their difference is $h u_{xx}+O(h^2)$.

Set
$$Q(x,y)=J(y)t_+^3/6+K(y)t_+^4/24,qquad v=u-Q.$$
For the error estimate, assume the lift coefficients are sufficiently smooth in $y$. The cubic term makes $v$ $C^3$ with piecewise bounded fourth derivatives. The quartic term also matches the fourth derivative traces. A one-variable Taylor formula on each stencil segment then gives uniform second-order consistency for centered axial or diagonal second differences on $v$. The segments can cross the interface. The proof uses the Lipschitz third directional derivative implied by the matched third derivatives and bounded one-sided fourth derivatives. A smooth cutoff equal to one near the interface can localize the lift.

Use the original stencil $L_h$ and solve
$$
L_h v_h=-t_+-LQ,quad v_h|_{partialOmega}=g-Q,quad
u_h=v_h+Q.
$$
Equivalently the only modification is the term $L_h Q-LQ$ in the right-hand side of the **original** equation for $u_h$. Use $LQ$, the analytic operator on the lift, when forming the corrected equation for $v_h$. Inserting $L_hQ$ into that equation would simply be a change of variables and would leave the solution and its residual unchanged. Use one system of unknowns across the interface, and evaluate derivatives with a common stencil or a continuous-slope reconstruction. Add the analytic derivative of $Q$ to derivatives of the remainder. The normal derivative of $Q$ at the interface is zero.

## Deciding whether a numerical error is small enough

Let $A_h=-L_h$, including identity rows for Dirichlet data. Suppose its row at node $i$ has the form $d_i z_i-sum_j w_{ij}z_j$ with $w_{ij}ge0$. Suppose a positive barrier $B$ satisfies $A_h B>0$ at every row. For any approximate remainder $widehat v$, let $r$ be its residual and $	au$ the consistency defect of the exact remainder sampled on the grid. Then
$$
|widehat v_i-v_i|le B_i max_j rac{|r_j|+|	au_j|}{(A_hB)_j}.
$$
To see this, take a row attaining $max_i |widehat v_i-v_i|/B_i$. The reverse triangle inequality and the nonnegative weights bound the residual at that row from below by that maximum times the barrier response. The same argument proves injectivity of the square discrete system. Boundary residuals are included if boundary values are inexact. For a derivative stencil $D_h$, the resulting pointwise flux error is bounded by its consistency defect plus its coefficientwise absolute sum against the value enclosure. This applies to an off-grid interface as well as an aligned one.

An arbitrary centered approximation of the mixed term has signed off-diagonals, so this particular certificate requires checking the actual matrix. When $a,cge|b|$, choose the second directional differences in the two axes with weights $a-|b|$, $c-|b|$, and the diagonal direction $(1,operatorname{sgn}b)$ with weight $|b|$. Here the diagonal derivative is along the unnormalized direction, with denominator $h^2$. This realizes the given second-order operator with nonnegative weights. The centered drift is allowed when the axial weights are at least $h|d|/2$ and $h|e|/2$. As one sufficient condition, if $fle0$ and $inf a>sup|d|$, $B=1+x(2-x)/2$ has strictly positive discrete response on the whole rectangle. With zero drift, exact Dirichlet data, and $a=1$, the sharper barrier $B=x(2-x)/2$ needs positivity only in the interior.

## Reproducible anisotropic heat calculation

Run `python heat.py` with NumPy and SciPy installed. The calculation uses constant normalized conductivity tensor
$$
M=egin{bmatrix}1&3/5\3/5&1end{bmatrix},
quad a=c=(1-t/4)^{-1},quad b=(3/5)a.
$$
Multiplication by $a$ makes this the source problem $a(partial_{xx}+2(3/5)partial_{xy}+partial_{yy})u+t_+=0$. In conduction units after division by $a$, the heat source is $(1-t/4)t_+$. Set $s=y-1$, $q=(s-(3/5)t)/(4/5)$, and
$$
v=(t^4-6t^2q^2+q^4)/10+2t+s,quad Q=-t_+^3/6+t_+^4/48.
$$
The change of coordinate $(t,s)mapsto(t,q)$ maps the normalized operator to the Laplacian, which annihilates the displayed harmonic polynomial and linear terms. The normalized operator on $Q$ is $-t_++t_+^2/4$, exactly canceling the source. The boundary data are the traces of $v+Q$. The target interface flux is $-(u_x+(3/5)u_y)=-13/5$ for this manufactured solution.

The corrected consistency defect is exactly $7h^2/320$. The script verifies this against each rational stencil evaluation. It treats the floating-point sparse solver output as exact binary rationals and encloses its error using an exact rational residual, the explicit discrete barrier, and the appropriate aligned or off-grid derivative reconstruction. It checks the bounds against independent exact values on all nodes and interfaces tested. On 96 intervals per side, the correction reduces the peak local defect from $3.473cdot10^{-3}$ to $9.494cdot10^{-6}$, and the max value error from $2.650cdot10^{-5}$ to $3.037cdot10^{-6}$. The rigorous value and interface flux enclosures are $4.748cdot10^{-6}$ and $1.003cdot10^{-3}$, rounded upward. The peak interface flux error is $6.410cdot10^{-4}$. On 97 intervals the interface is between columns and its flux error is $2.913cdot10^{-4}$, with certified bound $8.743cdot10^{-4}$. These estimates describe a manufactured load case with exact boundary data. They do not imply that unknown boundary data or an arbitrary sign-indefinite scheme have the same accuracy.

The project-format Lean pair in [the formal proof directory](formal/README.md) covers the trace algebra, the exact aligned stencil correction, and the finite-system residual bound. Its local trace equations are the differentiated PDE balances described above. They take compatible lower-order traces as hypotheses. The [companion Lean lemma](formal/Pasting.lean) proves that matching the one-sided normal slopes is equivalent to differentiability across the interface. The PDE transmission argument and the rational benchmark are supplied separately.
