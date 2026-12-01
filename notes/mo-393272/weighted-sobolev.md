# A weighted negative Sobolev norm and a Fourier obstruction

Titouan Vayer asks for a Fourier description of a weighted homogeneous Sobolev dual norm, with compact indicators and Gaussian densities as examples. We use the ordinary action of a finite signed measure, $L_\sigma(h)=\int h\,d\sigma$. Constants have zero energy, so a finite dual norm requires zero total mass. A weighted pairing against a function $f$ uses the signed measure $d\sigma=f\rho\,dx$ in the formulas below. [Source question and discussion](https://mathoverflow.net/questions/393272/dual-norm-for-weighted-sobolev-space) (CC BY-SA 4.0).

## A sharp formula on the real line

Let $\sigma=\mu-\nu$, where the positive finite measures $\mu,\nu$ have equal masses and are supported on $[a,b]$. Suppose $\rho\geq0$ and $k=1/\rho$ is finite and integrable on $(a,b]$. Write $J(t)=\sigma([t,\infty))$. With locally absolutely continuous potentials, the exact formula is

$$
\max_{\int_{\mathbb R}\rho |h'|^2\leq 1}\left|\int h\,d\sigma\right|^2
=\int_a^b J(t)^2 k(t)\,dt.
$$

Indeed, integrate $h(x)-h(a)=\int_a^x h'(t)\,dt$ against each measure and switch the order of integration. The constant terms cancel and the action equals $\int_a^b J h'$. Weighted Cauchy–Schwarz gives the bound. If the right side is $C>0$, an extremizer has derivative $Jk/\sqrt C$ on the interval and zero elsewhere. For $C=0$ the action vanishes. This proof allows atoms at the endpoints and throughout the interval. Related weighted cumulative-distribution formulas appear in work of Mroueh, Li, Sercu, Raj and Cheng. Mroueh also identifies the discrepancy with a weighted negative Sobolev norm. [Sobolev GAN](https://arxiv.org/abs/1711.04894) and [Regularized Finite Dimensional Kernel Sobolev Discrepancy](https://arxiv.org/abs/1805.06441).

For a dipole $\sigma=\delta_b-\delta_a$, the squared norm is $\int_a^b 1/\rho$. It equals $b-a$ for the indicator of a compact interval containing both points. If either point lies outside the interval and the atoms are distinct, the action is unbounded on the energy unit ball. A ramp supported in a zero-weight gap between the two points has zero energy and can be scaled arbitrarily. The supplementary Lean file checks this full interval-indicator classification. For $\rho(x)=c e^{-x^2/2}$, $c>0$, it equals $c^{-1}\int_a^b e^{x^2/2}\,dx$.

## What an ordinary Fourier multiplier would imply

Translating a dipole multiplies its ordinary Fourier transform by a phase. Thus every expression $\int w(\xi)|\widehat\sigma(\xi)|^2\,d\xi$ assigns the same value to all translates. For a continuous strictly positive density, the dipole formula makes this equivalent to translation invariance of every interval integral of $1/\rho$. Differentiating in the right endpoint forces $\rho$ to be constant. In particular no scalar multiplier of this form recovers all Gaussian-weighted dipole norms. The formal proof covers this assertion on the real line. It leaves open representations involving a kernel that couples frequencies or another spectral basis.

## A higher-dimensional argument for smooth positive weights

Here is an additional pen-and-paper argument. Let $\rho$ be strictly positive and $C^1$ on $\mathbb R^d$, $d\geq1$, and take $E_\rho(u)=\int\rho |\nabla u|^2$. Use smooth compactly supported test potentials to define the dual norm, or use their energy completion. Suppose an ordinary scalar Fourier multiplier describes the dual norm of every zero-mass signed measure with compactly supported continuous density, allowing infinite norms. Such a formula makes both the finite-norm class and its norm translation invariant.

For each $u\in C_c^\infty$ we recover $E_\rho(u)^{1/2}$ by taking the supremum of $|\int u q|/\|q\|_*$ over that class with finite positive dual norm. The upper bound follows from the definition. When $E_\rho(u)>0$, choose $q=-\operatorname{div}(\rho\nabla u)$. It is continuous, compactly supported and has zero integral. Integration by parts and Cauchy–Schwarz give $\|q\|_*\leq E_\rho(u)^{1/2}$, with equality at $u/E_\rho(u)^{1/2}$. Thus translating the test potential leaves its energy unchanged.

Fix a nonconstant smooth compactly supported bump $v$. Apply energy invariance to $v((\cdot-x)/\varepsilon)$ and its translate centered at $y$. Changing variables and cancelling $\varepsilon^{d-2}$ gives equality of the integrals of $\rho(x+\varepsilon z)|\nabla v(z)|^2$ and $\rho(y+\varepsilon z)|\nabla v(z)|^2$. Let $\varepsilon\downarrow0$. Compact support and continuity give $\rho(x)\int|\nabla v|^2=\rho(y)\int|\nabla v|^2$, hence $\rho(x)=\rho(y)$. This rules out the scalar multiplier for a Gaussian density in every dimension. It also avoids evaluating a point mass in dimensions where its dual norm could be infinite.
