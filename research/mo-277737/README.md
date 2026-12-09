# Interval shooting for a singular half-line wave equation

The question asks how to compute with

\[
-f''(x)+\frac{f(x)}{\sinh^2x}=\lambda f(x),\qquad x>0,
\]

despite the singularity at zero. At positive energy \(\lambda=k^2\), the useful numerical output is the scattering phase \(\delta_\infty(k)\). A quantum scattering calculation can use its enclosure to choose how far to integrate and to avoid identifying Dirichlet box levels as bound states. [Original MathOverflow question](https://mathoverflow.net/questions/277737/how-to-solve-this-operator-equation-numerically)

## The regular branch and the starting interval

Set \(\alpha=(1+\sqrt5)/2\). The origin exponents are \(\alpha\) and \(1-\alpha\), since \(1/\sinh^2x\sim x^{-2}\). The latter exponent is less than \(-1/2\), leaving the regular branch for the half-line operator. Set \(f(x)=(\sinh x)^\alpha u(x)\), \(u(0)=1\), and \(p(x)=(\sinh x)^{2\alpha}\). The transformed equation and its integral form are

\[
(p u')'=-q p u,\qquad q=k^2+\alpha^2,
\]

\[
u(x)=1-q\int_0^x \frac1{p(t)}\int_0^t p(s)u(s)\,ds\,dt.
\]

On \([0,a]\), positivity and monotonicity of \(p\) bound the inner quotient by \(t\|u\|_\infty\). Its limit at zero is zero. The integral operator is a contraction on continuous functions when \(z=qa^2/2<1\). When \(z<1/2\), the fixed point satisfies \(\|u\|_\infty\le1/(1-z)\) and \(u(x)\ge(1-2z)/(1-z)>0\) throughout the starting interval. Differentiating the integral form at \(a>0\) gives

\[
\alpha\coth a-\frac{qa}{1-qa^2}
\ ≤\ \frac{f'(a)}{f(a)}\ \u2264\ \alpha\coth a.
\]

The code checks that this bracket is positive, then maps it to the initial phase by \(\phi(a)=\operatorname{atan2}(k,f'(a)/f(a))\). This initializes an interval for the regular solution directly.

## Integration and tail error

Write \(f=R\sin\phi\), \(f'=kR\cos\phi\), and let \(V=1/\sinh^2x\). The scalar phase and amplitude equations are

\[
\phi'=k-(V/k)\sin^2\phi,\qquad (\log R)'=(V/k)\sin\phi\cos\phi.
\]

**Discretization.** For the right-hand side \(F(x,\phi)=\phi'\), the interval implementation encloses the second-order Taylor step from each endpoint. It uses the third derivative

\[
F_{xx}+2F_{x\phi}F+F_{\phi\phi}F^2+F_\phi(F_x+F_\phi F)
\]

over the step for the remainder. Here \(0\le\phi\le kx\) is an invariant region, since \(F(x,0)=k\) and \(F(x,kx)\le k\). Within it, \(0\le\phi'\le k\) follows from \(|\sin\phi|\le\phi\) and \(x\le\sinh x\). These bounds enclose each step’s phase throughout the Taylor remainder calculation. Uniqueness preserves order between the endpoint solutions. The implementation uses exact rational timestep locations and outward interval arithmetic for the transcendental quantities. [mpmath interval arithmetic](https://mpmath.org/doc/current/contexts.html#arbitrary-precision-interval-arithmetic-iv)

**Separating initial and accumulated errors.** Phase perturbations do not grow while \(x\le\pi/(2k)\), since then \(0\le\phi\le\pi/2\) and \(F_\phi\le0\). Later the derivative in phase has absolute value at most \(V/k\). Every error introduced at or after the start is amplified by at most \(\exp(2/\pi)\), using \(\int_A^\infty V(x)\,dx=\coth A-1\le1/A\) with \(A=\pi/(2k)\). Multiplying the initial interval width by this factor bounds its contribution. Multiplying the sum of local endpoint enclosure widths by the same factor bounds the discretization and interval arithmetic contribution. Direct endpoint propagation often gives a tighter total interval than adding these separate upper bounds.

**Truncation.** With \(\delta(x)=\phi(x)-kx\), the phase drift lies between \(-V(x)/k\) and zero. The exact contribution after the cutoff \(b\) is therefore enclosed by

\[
\delta(b)-\frac{2}{k(e^{2b}-1)}\ \le\ \delta_\infty\ \le\ \delta(b).
\]

For a tail tolerance \(\eta>0\), it suffices to take \(b\ge\tfrac12\log(1+2/(k\eta))\). The phase equations are the variable-phase form of half-line scattering. [Variable-phase background](https://cpc.ihep.ac.cn/article/doi/10.1088/1674-1137/ae5884)

## Spectrum and independent reference

The log amplitude has a finite limit, so at every \(k>0\) a reconstructed wave approaches a positive-amplitude sinusoid with the limiting phase. Lean proves that its squared magnitude has infinite integral using disjoint intervals around successive sinusoidal maxima. At a positive starting point, any real nonzero solution of the linear ODE has a nonzero pair \((f,f'/k)\). Initializing phase and amplitude from that pair reconstructs the solution by uniqueness. Positive energies belong to the continuous scattering spectrum of this generalized Pöschl–Teller potential. [Camara da Silva, Lima, and Pereira, half-line spectrum and scattering](https://arxiv.org/abs/2308.04596)

On the natural quadratic-form domain, a bound state would satisfy \(\lambda\int |f|^2=\int(|f'|^2+V|f|^2)\). Because \(V>0\) everywhere on \((0,\infty)\), the right-hand side is strictly positive for a nonzero state. This excludes both negative and zero bound states. The [finite-box calculations](BOX.md) separately bracket the positive Dirichlet levels created by a right-hand boundary.

For an independent analytic check, substitute \(z=e^{-2x}\). The outgoing mode is

\[
z^{-ik/2}(1-z)^\alpha\,{}_2F_1(\alpha,\alpha-ik;1-ik;z).
\]

At the origin its irregular coefficient is proportional to \(\Gamma(1-ik)/\Gamma(\alpha-ik)\), with a positive real factor. Canceling the irregular coefficient with the conjugate mode gives the analytic phase \(\operatorname{Im}[\log\Gamma(\alpha-ik)-\log\Gamma(1-ik)]\), on the branch continuous from zero frequency. The comparison evaluates this expression at 65 decimal digits. [NIST hypergeometric connection formulas](https://dlmf.nist.gov/15.8)

## Benchmarks

Each run starts at \(a=0.001\), stops at \(b=11\), and takes 1,440 interval Taylor steps with maximum step \(0.008\). Phase values and error widths are in radians. The three width columns are separate conservative upper bounds, and the phase column gives the direct enclosure.

| \(k\) | Enclosed phase | Analytic reference | Initial width | Integration width | Tail width |
|---:|---:|---:|---:|---:|---:|
| 0.05 | [−0.0358964149, −0.0358951837] | −0.0358957583 | < 1.0e−10 | < 9.0e−5 | < 1.2e−8 |
| 0.2 | [−0.1414934435, −0.1414884410] | −0.1414907850 | < 4.0e−10 | < 3.5e−4 | < 2.9e−9 |
| 1 | [−0.5408959213, −0.5408580072] | −0.5408757098 | < 2.7e−9 | < 1.8e−3 | < 5.7e−10 |
| 5 | [−0.8717981387, −0.8711845801] | −0.8714669290 | < 1.1e−7 | < 7.3e−3 | < 1.2e−10 |

At \(k=1\), halving the maximum step gives [−0.5408804068, −0.5408715887] in 2,803 steps. The tests also check that the decimal display rounds outwards, that the error components cover the reported widths, and that an uncontrolled starting point is rejected.

From this directory run `python scattering.py`, `python -m unittest discover -v` and `python box_levels.py`. For the Lean sources, set `OMA_FC` to a built Lake project with Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, then run `bash check.sh` and `bash check_finite_box.sh` with that Lean toolchain on PATH. The project-format pair was locally accepted by the official checker.
