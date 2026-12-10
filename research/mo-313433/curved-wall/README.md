# Two diffusivities at a moving absorbing wall

[MO 313433](https://mathoverflow.net/questions/313433) compares the solutions of the same Dirichlet heat problem on $x<c(t)$ at two different diffusivities. The relative rate at which the coefficients separate, the wall history, the initial pulse and the observation point all matter. In [PR 183326](https://github.com/lefttosolve2/open-math-agents/pull/183326), jh005479-sudo shows nonuniversality using a fixed smooth pulse and an affine wall. Here the comparison laws concern specified small- and large-diffusivity regimes, including a genuinely accelerating wall. No new root formalization is proposed.

For a concrete design decision, consider a sensor behind a moving, perfectly absorbing thermal or solute boundary. In the nondimensional example below, the straight-wall leading estimate for the ratio of readings is 8. Including the wall's motion certifies a ratio between **7.607241 and 7.690178**. A procedure requiring 3% relative agreement with the prediction 8 must resolve the wall history in this example.

## Setting

Fix an observation time $T>0$ and $x<c(T)$. Write $u_k$ for the Dirichlet solution of $u_t=k u_{xx}$ on $(-\infty,c(t))$ with the common initial pulse $f$. The notation $k$ denotes diffusivity. Take $c\in C^2[0,T]$, $0\le f(\xi)\le C e^{-a\xi^2}$ for some $a>0$, with nonzero, continuous initial data. Compatibility $f(c(0))=0$ can be imposed for classical continuity at the corner. These conditions describe a nonnegative subclass of the original one-sided hypothesis. The kernel bounds below also make sense independently of $f$. For the small-diffusivity statements extend $f$ boundedly and continuously to the whole line if needed, with no effect on the killed solution. All following limits are at fixed interior $x$ and fixed $T$.

## Small diffusivity and repeated grazing

Let $K=\{s\in[0,T]:c(T-s)=x\}$, with times measured backwards from the sensor. For a standard one-dimensional Brownian motion $W$ the time-reversed Dirichlet representation is
$$u_k(x,T)=\mathbb E\!\left[f(x+\sqrt{2k}\,W_T)\,\mathbf1\{x+\sqrt{2k}\,W_s<c(T-s)\text{ for all }s\in[0,T]\}\right].$$
It follows either by backward Itô stopping applied to $u_k(x+\sqrt{2k}W_s,T-s)$ up to the first contact, or from the killed heat kernels. The strict boundary convention has the same kernel.

* If $x<\min c$, the limit is $f(x)$.
* If $x>\min c$, the limit is zero. More precisely, at any reversed time $s>0$ with $\delta=x-c(T-s)>0$, $0\le u_k(x,T)\le\|f\|_\infty e^{-\delta^2/(4ks)}$. Survival requires $W_s<-\delta/\sqrt{2k}$.
* If $x=\min c$, the limit is $f(x)\Pr(\sup_{s\in K}W_s<0)$. This holds for an arbitrary closed contact set.

For the last assertion, $K$ is compact and bounded away from 0 because the observation point is strictly interior at $T$. On paths with negative maximum on $K$, continuity gives an entire neighbourhood of $K$ with negative path values. On its compact complement the wall has a positive gap above $x$, while the path is bounded. Such paths survive for all sufficiently small $k$. A path positive at a contact time never survives. The maximum has no atom at zero: choose $0<a_0<\min K$ and write it as $W_{a_0}+\max_{s\in K}(W_s-W_{a_0})$, the sum of an independent nondegenerate Gaussian and a finite random variable. Bounded convergence now gives the assertion. An analogous uniform gap argument proves the first case.

One isolated contact retains half of $f(x)$. For precisely two contacts $0<a<b$, the retained fraction is $1/4+\arcsin\sqrt{a/b}/(2\pi)$. Indeed the pair $(W_a,W_b)$ has correlation $\sqrt{a/b}$; the intersection of its two sign half-planes in isotropic Gaussian coordinates has angle $\pi/2+\arcsin\sqrt{a/b}$. If instead $K=[a,b]$, the fraction is $\pi^{-1}\arcsin\sqrt{a/b}$. To see this, condition on $W_a$ and use the reflection principle for the future supremum on $[a,b]$: it has the law $\sqrt{b-a}|N_2|$ independent of $W_a=\sqrt a\,N_1$. The event $\sqrt a\,N_1+\sqrt{b-a}|N_2|<0$ is a wedge of angle $2\arctan\sqrt{a/(b-a)}$. At $a/b=1/4$, two contacts retain **one third**, while contact throughout the intervening interval retains **one sixth**. Smooth wall histories can realize both sets, by choosing a smooth nonnegative gap that vanishes precisely on the chosen set.

## Large diffusivity and the first effect of curvature

Put $y=c(T)-x$, $z=c(0)-\xi$, and let
$$M_1=\int_0^\infty z f(c(0)-z)\,dz,\qquad
A_T=\frac{2}{\sqrt\pi}\int_0^T c''(s)\sqrt{\frac{s(T-s)}{T}}\,ds.$$
Then
$$
u_k(x,T)=\frac{y M_1}{\sqrt{4\pi}(kT)^{3/2}}
               \left[1-\frac{A_T}{\sqrt k}+O(k^{-1})\right].
$$
The constants can depend on $c,T,f,x$. The leading term depends on the endpoint distances to the wall. The next term depends on the acceleration history, and vanishes for an affine wall. If $\alpha,\beta\to\infty$ with arbitrarily separated rates, division gives
$$
\frac{u_\alpha}{u_\beta}
=\left(\frac{\beta}{\alpha}\right)^{3/2}
 \left[1-A_T(\alpha^{-1/2}-\beta^{-1/2})
          +O(\alpha^{-1}+\beta^{-1})\right].
$$
Positivity and nonzero initial mass ensure $M_1>0$. The leading term need not apply to signed initial data with a cancelled first moment. If $\alpha\downarrow0$, $\beta\to\infty$, and the small-diffusivity limit is positive, the two results above likewise give $u_\alpha/u_\beta\sim\beta^{3/2}\sqrt{4\pi}T^{3/2}f(x)p/(yM_1)$ using the corresponding survival fraction $p$.

### Proof and remainder control

Write $\sigma=\sqrt{2k}$ and $b=c'$. For forward diffusion in the distance coordinate, $dY=b(s)ds+\sigma dB_s$ killed at 0. Its forward density solves $v_t=k v_{yy}-b v_y$, exactly the transformed heat equation for $v(y,t)=u_k(c(t)-y,t)$. Let $K_b(z,y)$ denote the killed transition density from $z>0$ to $y>0$. The flat-wall kernel is
$$K_0=\frac{e^{-(z-y)^2/(2\sigma^2T)}-e^{-(z+y)^2/(2\sigma^2T)}}{\sqrt{2\pi\sigma^2T}}.$$
Girsanov's formula for deterministic bounded drift, with integration by parts on a bridge, gives
$$
\frac{K_b}{K_0}= e^{D/\sigma^2}
 \mathbb E_{z,y}^{+}\exp\!\left[-\frac1{\sigma^2}\int_0^T b'(s)Y_s\,ds\right],
\qquad
D=b(T)y-b(0)z-\frac12\int_0^T b(s)^2\,ds .
$$
The expectation is under the driftless bridge conditioned to stay positive. This identity conditions the deterministic-drift exponential likelihood on survival and the final point. The path integral with a smooth deterministic integrand has the displayed endpoint form. [Moving boundaries, Bessel bridges and linear potentials](https://doi.org/10.3150/12-BEJ420)

The killed Brownian bridge is a three-dimensional Bessel bridge. Indeed the radial transition density of three-dimensional Brownian motion at variance $\sigma^2$ is $(y/z)K_0(z,y)$, obtained by integrating its Gaussian density over the sphere. These factors telescope and cancel in every bridge finite-dimensional distribution. Thus, taking the radius of three-dimensional Brownian motion started at $ze_1$ and conditioned on terminal **radius** $y$ gives the required law. Given its terminal direction $\Theta$, the full bridge admits the representation
$$Y_s=\left|\sigma G_s+(1-s/T)ze_1+(s/T)y\Theta\right|,$$
where $G$ is a standard centred three-dimensional Brownian bridge independent of $\Theta$. No uniformity of the direction distribution is assumed. In particular, for $R_s=|G_s|$,
$$ |Y_s-\sigma R_s|\le(1-s/T)z+(s/T)y=:d_s .$$
[Bessel and killed-Brownian bridge identity](https://arxiv.org/pdf/1012.2038)

Set $h_s=s(T-s)/T$, $I=\int b' R_s ds$, $L=\int |b'|\sqrt{h_s}\,ds$, $J=\int |b'|d_s\,ds$. A standard three-dimensional Gaussian has mean radius $2\sqrt{2/\pi}$ and mean squared radius 3. Hence $m=\mathbb E I=2\sqrt{2/\pi}\int b'\sqrt{h_s}\,ds$, and $m/\sigma=A_T/\sqrt k$. The exponent in the expectation differs from $-I/\sigma$ by at most $J/\sigma^2$.

The flat kernel divided by $yz/(\sqrt{4\pi}(kT)^{3/2})$ is between $\exp(-(z^2+y^2)/(2\sigma^2T))$ and 1. Indeed the ratio is $e^{-(z-y)^2/(2\sigma^2T)}\int_0^1 e^{-2zyu/(\sigma^2T)}du$; use Jensen for the lower end. If $H$ denotes the moving kernel divided by that same leading term, and $C=|D|+J+(z^2+y^2)/(2T)$, it follows that
$$
|H-1+m/\sigma|
\le \frac{1}{\sigma^2}\left[
  C e^{C/\sigma^2}\mathbb E e^{|I|/\sigma}
  +\tfrac12\mathbb E(I^2 e^{|I|/\sigma})\right].
$$
This follows from $|e^v-1|\le |v|e^{|v|}$ for the residual exponent and $|e^{-v}-1+v|\le v^2e^{|v|}/2$ for $v=I/\sigma$.

For explicit domination, if $L>0$, Jensen applied with time weights $|b'|\sqrt{h_s}/L$ gives $\mathbb E e^{|I|/\sigma}\le\mathbb E e^{L Z/\sigma}$ and $\mathbb E[I^2e^{|I|/\sigma}]\le L^2\mathbb E[Z^2e^{L Z/\sigma}]$, where $Z$ has the radius law of a standard three-dimensional Gaussian. The first is bounded by $2^{3/2}e^{L^2/\sigma^2}$ and the second by $6\cdot2^{3/2}L^2 e^{L^2/\sigma^2}$ for the weighted expression. Use $LZ/\sigma\le Z^2/4+L^2/\sigma^2$ in the Gaussian density. The $L=0$ case has $I=0$. Finally $C=O(1+z^2)$, so $z f(c(0)-z)$ times the square bracket in the remainder bound is bounded by an integrable function for all sufficiently large $\sigma$. Integration proves the expansion.

## Finite error at a curved wall

Take $T=1$, $c(t)=t(t-1)$, $x=-3/20$ and a nonzero nonnegative pulse supported at initial wall distances $1/10\le z\le1/5$. Compare with the stationary wall $c=0$, whose initial and final positions coincide with the moving wall. Here $A_T=\sqrt\pi/2$, $L=\pi/4$, $J=z+y$, $D=z+y-1/6$. Since $I\ge0$,
$$1-m/\sigma\le\mathbb E e^{-I/\sigma}\le1-m/\sigma+\frac{3L^2}{2\sigma^2}.$$
The upper bound uses $e^{-v}\le 1-v+v^2/2$ for $v\ge0$ and $\mathbb E I^2\le3L^2$ by Jensen. Consequently, for these positive lower factors,
$$
e^{-1/(6\sigma^2)}(1-m/\sigma)
\le \frac{K_b}{K_0}
\le e^{(2(y+z)-1/6)/\sigma^2}
       \left(1-m/\sigma+\frac{3L^2}{2\sigma^2}\right).
$$
The bounds hold after positive weighted integration over the pulse, replacing $z$ on the right by $1/5$. To compare the two absolute diffusivities use the exact flat-kernel bounds above before taking the ratio.

| Quantity | Rigorous outward enclosure |
|---|---:|
| Curved / stationary reading at $k=100$ | [0.910618, 0.918450] |
| Curved / stationary reading at $k=400$ | [0.955489, 0.957484] |
| Curved reading at 100 / curved reading at 400 | [7.607241, 7.690178] |

Run `python check.py` for the finite bounds using rational arithmetic, alternating-series bounds for Machin's formula, integer square roots and power-series tails for the exponential. `python airy_check.py` independently evaluates the parabolic-wall problem for $f(-z)=((z-1/10)(1/5-z))^3$ on the support interval and zero elsewhere. After conjugation the Dirichlet operator is $-k\partial_{yy}+y/k$; the Airy spectral series gives the readings 0.916018837 and 0.956873710 relative to the stationary wall, and the ratio of the two absolute curved-wall readings is 7.657772278. This last check uses floating-point SciPy and checks agreement between 600 and 900 modes. The rigorous endpoints come from the inequalities, independently of the spectral calculation.
