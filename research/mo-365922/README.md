# Checking a heat-spreader plate coupled to a coolant stream

[MathOverflow 365922](https://mathoverflow.net/questions/365922) asks how to solve a steady Laplace equation in a plate when its top boundary exchanges heat with a flowing fluid. Cosine modes eliminate the two-dimensional elliptic interior. An exact change of variables removes the exponential integral from the coolant boundary condition. For the stated signs this gives an existence and residual certificate away from a computable set of possible resonances. The heat-conserving signs give existence and uniqueness for all positive transfer coefficients.

## Boundary conventions and energy

Let the plate occupy $0<x<L,\ 0<y<\ell$. Its sides have $T_x=0$ and its lower face has $T_y=g$. Let $U(x)=T(x,\ell)$ and write $t'=\alpha(U-t)$ with $t(0)=t_i$. At the top write $T_y(x,\ell)=s\zeta(U-t)$, where $s=+1$ gives the source and $s=-1$ gives heat transfer out of a hotter plate. For $\gamma>0$, the source has $g=\gamma$ and the conservative heating problem has $g=-\gamma$.

For dimensional coordinates and conductivity $k_{\rm p}$, the outward bottom heat flux is $k_{\rm p}g$ and the outward top heat flux is $-k_{\rm p}s\zeta(U-t)$. This follows from Fourier's law $-k_{\rm p}\nabla T$, since the outward normal points down at the bottom and up at the top. With a positive film coefficient $h_{\rm c}=k_{\rm p}\zeta$ and coolant heat capacity rate per unit width $C'=h_{\rm c}/\alpha$, the fluid gains heat at rate $h_{\rm c}(U-t)$. Only the $s=-1$ law supplies this same energy from the plate. The literal signs have outward heat flow at the bottom and inward heat flow at the top when averaged along the plate.

Integration of the Laplace equation with the insulated sides gives $\int_0^L T_y(x,\ell)\,dx=gL$. Integration of the fluid equation now gives

$$
t(L)-t_i=\frac{\alpha gL}{s\zeta}.
$$

Flipping both signs leaves the computed outlet temperature unchanged. A coupled energy check therefore compares the plate's outward top heat with the fluid gain, alongside the plate's own balance.

## Direct solution for the top trace

Put $u=U-t_i$, let $Jf(x)=\int_0^x f(r)\,dr$, and let $Kf(x)=\alpha\int_0^x e^{-\alpha(x-r)}f(r)\,dr$. The fluid fluctuation is $Ku$. Let $S$ be the cosine multiplier with

$$
\mu_j=j\pi/L,\qquad S_j=\mu_j\tanh(\mu_j\ell),\qquad S_0=0.
$$

The harmonic extension of a top cosine is $\cos(\mu_jx)\cosh(\mu_jy)/\cosh(\mu_j\ell)$. Its top derivative is $S_j\cos(\mu_jx)$, while the bottom and two side derivatives vanish. Add $t_i+g(y-\ell)$ to the extension of $u$ to match the nonzero bottom flux. The equation for its top trace is

$$
(S-s\zeta(I-K))u=-g.
$$

For any $f$, $(Kf)'=\alpha(f-Kf)$ and $Kf(0)=0$, so $(I+\alpha J)(I-K)f=f$. The inverse identity also follows by solving the initial-value problem for $K$. Applying this inverse to the wall equation gives

$$
\big(S+\alpha JS-s\zeta I\big)u=-g(1+\alpha x).
$$

The term $JS$ simply maps normalized cosine mode $j>0$ to the corresponding normalized sine with coefficient $\tanh(\mu_j\ell)$ and kills the constant. Thus $\|JS\|_{2\to2}\le1$. The cosine-to-sine matrix is computed exactly by integrating $\cos(\mu_i x)\sin(\mu_j x)$ using the sum-of-angles formulas. The coolant can be reconstructed mode by mode from

$$
K[\cos(\mu_j\,\cdot)](x)=
\frac{\alpha}{\alpha^2+\mu_j^2}
\left[\alpha(\cos(\mu_jx)-e^{-\alpha x})+\mu_j\sin(\mu_jx)\right].
$$

Use the normalized cosine basis in $L^2(0,L)$ and the operator domain $\{u:\sum_j S_j^2|u_j|^2<\infty\}$. If $d=\inf_j|S_j-s\zeta|>\alpha$, the bounded composition $\alpha JS (S-s\zeta I)^{-1}$ has norm at most $\alpha/d<1$. The Neumann series gives a unique solution. Given an approximate trace $v$ and its full continuum residual $r=(S+\alpha JS-s\zeta I)v+g(1+\alpha x)$, the same estimate gives

$$
\|u-v\|_2\le \frac{\|r\|_2}{d-\alpha},\qquad
\|S(u-v)\|_2 \le \|r\|_2+(\zeta+\alpha)\|u-v\|_2.
$$

For the conservative sign, directly use $(S+\zeta I)-\zeta K$. The integral kernel of $K$ is nonnegative and both its row and column integrals are at most $1-e^{-\alpha L}$. Cauchy–Schwarz with the kernel as weight gives the same upper bound on its $L^2$ operator norm. Since $\|\zeta(S+\zeta I)^{-1}\|\le1$, the Neumann series gives uniqueness for every positive $\alpha,\zeta$, and the inverse has norm at most $e^{\alpha L}/\zeta$. This also yields a residual bound from the original wall equation when the transformed gap test is inconclusive.

The resulting $L^2$ solution has enough regularity for the boundary conditions. The domain of $S$ gives $u\in H^1(0,L)$ because $S_j$ grows linearly. The transformed equation then gives $Su\in H^1$ since $J$ maps $L^2$ into $H^1$. Even reflection extends an $H^1(0,L)$ function to a periodic $H^1$ function, so $\sum_j j^2 S_j^2|u_j|^2<\infty$. Cauchy–Schwarz now gives absolute convergence of the first derivative series on the closed plate. The lift is harmonic in the interior, with continuous boundary fluxes.

For the literal sign, failure of the gap test requires a stronger inverse estimate or a resonance check. The transformed real operator $S+\alpha JS$ has compact resolvent because $S$ has compact resolvent and $JS$ is bounded. Its real positive eigenvalues are precisely the possible resonant values of $\zeta$. They can occur for positive $\alpha$. For example, take $\alpha$ less than a third of the distance of a fixed $S_j>0$ from its neighboring eigenvalues and zero. The resolvent Neumann series on a circle of radius larger than $\alpha$ and smaller than half that distance gives continuous rank-one spectral projections along the perturbation from zero to $\alpha$. Exactly one eigenvalue remains inside the circle. It is real by conjugation and positive by the choice of circle. At that $\zeta$ the equation cannot have a unique solution. This accounts for the literal parameter range without assuming unconditional well-posedness.

## A certificate for the plate's hottest point

Let $e=u-v$. Parseval controls the constant cosine coefficient by $\|e\|_2$. For the other modes use $S_j\ge(j\pi/L)\tanh(\pi\ell/L)$ and $\sum j^{-2}=\pi^2/6$. Cauchy–Schwarz bounds the error of the harmonic lift at any point in the plate by

$$
\frac{\|e\|_2}{\sqrt L}
+ \frac{\sqrt{L/3}}{\tanh(\pi\ell/L)} \|S e\|_2.
$$

The factor $\cosh(\mu_jy)/\cosh(\mu_j\ell)\le1$ for $0\le y\le\ell$, so the bound includes both faces and every interior point. For the approximate harmonic field, reflect across the insulated sides to obtain a periodic strip. Its maximum lies on the top or bottom, by the harmonic maximum principle. A uniform grid on those faces plus an explicit Lipschitz bound for each finite cosine polynomial encloses the approximate maximum. Combining with the residual estimate encloses the exact continuum maximum. This certifies the maximum of the specified constant-property model.

The harmonic wall and the plug-flow approximation are standard ingredients of conjugate heat transfer. Published work also treats velocity-profile shear, axial fluid conduction and two-stream geometries, which require different equations. [Laminar counterflow with axial and transverse wall conduction](https://www.sciencedirect.com/science/article/abs/pii/S0017931016310687), [Parallel-plate heat exchanger model and plug-flow approximation](https://pmc.ncbi.nlm.nih.gov/articles/PMC5882693/)

## A cold-plate design test

The benchmark uses a 50 mm by 5 mm section with constant conductivity $167\,\mathrm{W/(m\,K)}$, the stated reference value for Al 6061–T6. The film coefficient $8{,}000\,\mathrm{W/(m^2\,K)}$, heat capacity rate per width $1{,}600\,\mathrm{W/(m\,K)}$, bottom load magnitude $300\,\mathrm{kW/m^2}$ and inlet $25^\circ\mathrm C$ are specified inputs for this design example. [ASM material property table](https://www.asminternational.org/wp-content/uploads/files/16857723/16857723-preview.pdf#page=3)

| Quantity | Source signs | Heat-conserving signs |
|---|---:|---:|
| Coolant outlet | 34.375 °C | 34.375 °C |
| Plate bottom outward heat per unit width | +15,000 W/m | −15,000 W/m |
| Plate top outward heat per unit width | −15,000 W/m | +15,000 W/m |
| Coolant gain per unit width | +15,000 W/m | +15,000 W/m |
| Certified maximum plate temperature | [72.897, 72.942] °C | [78.877, 78.901] °C |

At an illustrative 76 °C plate limit, the original signs give a false pass. The physically conserving model exceeds the limit even though the coolant outlet is identical. The illustrative setup uses standard material reference data. Actual plate properties, film transfer and design limits need separate calibration.

The solver normalizes both coordinates by the plate length and uses 128 modes. It solves the finite projected system in double precision, then treats those output coefficients as a finite polynomial with specified decimal coefficients. It integrates the square of the **continuum** residual in Arb ball arithmetic using orthogonality and exact integrals of sine, cosine and the affine forcing. It sums enough diagonal multipliers to verify the gap because the remaining multipliers increase. The checked residuals are below 0.001799 and 0.001819 in the normalized coordinates, giving whole-plate error bounds below 0.01610 °C and 0.00856 °C, respectively. Ball evaluation of both face polynomials on 1,025 grid points bounds their maxima after adding the derivative margin and the error bars.

An independent conservative control-volume solve integrates the coolant equation exactly over each cell with that cell's top wall temperature held constant. It uses the resulting mean wall-to-fluid exchange as the solid's face flux. At $256\times32$ resolution the maximums are 72.913220 °C and 78.886460 °C. The respective algebraic residuals are below $1.4\times10^{-8}$ in normalized matrix units. Each plate balance and the predicted outlet energy close within 0.001 W/m in the check. At the interface the source signs produce a 30,000 W/m disagreement between plate top outward heat and fluid gain; the conserving version closes within 0.001 W/m.

## Replay and scope of the formal proof

Install NumPy, SciPy and python-flint, then run from this directory:

```bash
python benchmark/plate.py
bash formal/check.sh /path/to/pinned-project
bash formal/project_check.sh /path/to/pinned-project /path/to/checker-with-catalog
```

Lean proves the exact harmonic lift and the boundary derivatives, its flux primitive, the exact axial response for each cosine, the coolant outlet identity given the integrated plate balance, and the perturbation/residual bound. The written derivation proves the integrated plate balance and connects these facts through the cosine expansion to existence, uniqueness conditions and the whole-plate temperature certificate. The benchmark independently checks the continuum residual and the largest plate temperature with real ball arithmetic.
