# A certified displacement approximation for the forced Duffing oscillator

Andrew’s question asks for displacement from specified initial displacement and velocity under periodic drive, and gives a slow amplitude and phase system. The exact rotating-coordinate equations and the residual certificate below work through zero amplitude and across resonance. They also apply to a measured forcing history on a finite interval. [Original MathOverflow question](https://mathoverflow.net/questions/382717/solve-nonlinear-forced-and-damped-duffing-oscillator)

## Exact coordinates and the slow-model signs

For the equation $x''+2\gamma x'+\omega^2 x+\beta x^3=F(t)$, choose carrier $\Omega\ne0$ and set $\theta=\Omega t$. With $v=x'$, define

$$X=x\cos\theta-(v/\Omega)\sin\theta,\qquad Y=x\sin\theta+(v/\Omega)\cos\theta.$$

Then $x=X\cos\theta+Y\sin\theta$ and $v=\Omega(-X\sin\theta+Y\cos\theta)$. Write $S=F-2\gamma v+(\Omega^2-\omega^2)x-\beta x^3$. The equivalent system is $X'=-(S/\Omega)\sin\theta$ and $Y'=(S/\Omega)\cos\theta$. Set $X(0)=x(0)$ and $Y(0)=v(0)/\Omega$ and integrate this smooth system. These equations are an exact initial-value formulation.

For $F=f\cos\theta$, average one carrier cycle with $X,Y$ held fixed. Put $a^2=X^2+Y^2$, $h=f/(2\Omega)$, $\delta_*=(\Omega^2-\omega^2)/(2\Omega)$ and $\kappa=3\beta/(8\Omega)$. The detuning $\delta_*$ equals $\Omega-\omega$ to first order near resonance. The averaged equations are

$$X'=-\gamma X-(\delta_*-\kappa a^2)Y,\qquad Y'=-\gamma Y+(\delta_*-\kappa a^2)X+h.$$

For $X=a\cos\Psi$ and $Y=a\sin\Psi$, the phase-lag convention is $x\approx a\cos(\Omega t-\Psi)$. For $a>0$ the averaged system becomes $a'=-\gamma a+h\sin\Psi$ and $\Psi'=\delta_*-\kappa a^2+(h/a)\cos\Psi$. With the signs as posted, the Cartesian ordinate instead contains $h(Y^2-X^2)/(X^2+Y^2)$. Its axis limits at the origin are $-h$ and $h$. Lean checks the posted ordinate, the absence of a continuous extension for $h\ne0$, and the corrected smooth Cartesian form. The carrier-cycle calculation describes the reduced candidate, whose fidelity is assessed against the full equation below.

## Residual, displacement, and peak response

Compute a differentiable candidate $\tilde x$ with $\tilde v=\tilde x'$. Its residual is $r=\tilde x''+2\gamma\tilde x'+\omega^2\tilde x+\beta\tilde x^3-F$. Obtain enclosures for $|r|\leq\rho$ and for the exact and candidate displacements on the interval. One explicit weak-cubic candidate comes from the linear forced solution $x_0$ with the same initial data. Its residual is $\beta x_0^3$. In the underdamped case let $G(t)=e^{-\gamma t}\sin(t\sqrt{\omega^2-\gamma^2})/\sqrt{\omega^2-\gamma^2}$. The corrected approximation $x_1(t)=x_0(t)-\beta\int_0^t G(t-s)x_0(s)^3\,ds$ has residual $\beta(x_1^3-x_0^3)$, which can be bounded using the same displacement tubes. A numerical candidate can instead use a smooth enclosable interpolant. For piecewise interpolants, propagate across each piece with the incoming state error.

Write $e=x-\tilde x$ and $w=v-\tilde v$. Then $e'=w$ and $w'=-2\gamma w-a(t)e-r$ with incremental stiffness $a(t)=\omega^2+\beta(x^2+x\tilde x+\tilde x^2)$. In the energy norm $E=c^2e^2+w^2$, choose $c>0$ and verify $|a-c^2|\leq b$. The symmetric part of the homogeneous error evolution in $(ce,w)$ has largest eigenvalue at most

$$\ell=\sqrt{\gamma^2+(b/(2c))^2}-\gamma.$$

The matrix bound is exact in the worst case over the stiffness interval. Applying it to $\sqrt{E}$ and taking a regularized limit at zero gives

$$\sqrt{E(t)}\leq e^{\ell t}\sqrt{E(0)}+\rho\begin{cases}(e^{\ell t}-1)/\ell,&\ell\ne0,\\t,&\ell=0.\end{cases}$$

For a stable floating-point evaluation when $\ell t$ is small, use `expm1` and the displayed limit at zero. When $\gamma>0$, rationalize the difference defining $\ell$ to avoid cancellation. Dividing the right side at the horizon by $c$ bounds the difference in peak absolute displacement over that interval. For a hardening spring ($\beta\geq0$) and both displacements bounded by $A$, choose $c^2=\omega^2+3\beta A^2/2$ and $b=3\beta A^2/2$. The exact displacement tube can start with $\omega^2x(t)^2\leq H(0)+F_0^2t/(4\gamma)$ for $\omega,\gamma>0$ and $|F|\leq F_0$, where $H=v^2+\omega^2x^2+\beta x^4/2$. This follows by completing the square in the exact energy derivative.

The certificate bounds finite-time error for the specified differential equation, with the given initial error and residual. For experimental predictions, parameter uncertainty and model mismatch also have to be enclosed before making a guaranteed peak claim. At long horizons an interval can grow too wide for a useful peak decision. Global bifurcation and Chirikov resonance-overlap analysis are outside this verification. The public Silverbox dataset is a measured electronic implementation of the same cubic-spring oscillator family. [Silverbox benchmark](https://www.nonlinearbenchmark.org/benchmarks/silverbox) · [Wigren and Schoukens](https://doi.org/10.23919/ECC.2013.6669201)

## Sheared error norm for longer horizons

The separate `companion/Sheared.lean` proof uses $z=ce$ and $y=w+\gamma e$. The homogeneous error matrix has diagonal entries $-\gamma$ and off-diagonal entries $c$ and $-(a-\gamma^2)/c$. If $|c^2-a+\gamma^2|\leq b$, its logarithmic norm is at most $\ell=-\gamma+b/(2c)$. The same signed-rate propagation formula applies, including negative rates that contract earlier errors. On each interval of constant certified rate and residual bound, the scalar envelope is monotone, so the whole-piece peak uses the larger of the incoming and outgoing radii, divided by $c$. With Lake on `PATH`, run `bash companion/check.sh /path/to/pinned-lake-project` from this folder. The supplied project should have the pinned Lean 4.33.1 and Mathlib cache. The script builds the supporting theorems in a temporary directory and prints their axiom dependencies.

The upstream-format statement and proof passed the official local project checker with the three standard axioms. [Project proof receipt](https://lefttosolve.com/r/74374)
