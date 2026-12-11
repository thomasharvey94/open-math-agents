# How many modes does the exponential spatial model need?

For a 1 km transect with a 200 m exponential correlation length, an emulator needs **11 ideal Karhunen–Loève (KL) modes to leave at most 10% of integrated variance**, or **21 modes to leave at most 5%**. These counts assume unit marginal variance, a continuous one-dimensional field and exact access to the retained mode coefficients. A point sensor measures a different function of the field.

| Length / correlation length | Residual target | Minimum modes | Residual with one fewer | Residual at minimum |
|---:|---:|---:|---:|---:|
| 1 | 10% | 3 | [0.123185, 0.123186] | [0.078096, 0.078097] |
| 1 | 5% | 5 | [0.056767, 0.056768] | [0.044489, 0.044490] |
| 5 | 10% | 11 | [0.104827, 0.104828] | [0.095135, 0.095136] |
| 5 | 5% | 21 | [0.051742, 0.051743] | [0.049237, 0.049238] |
| 20 | 10% | 41 | [0.101553, 0.101554] | [0.099094, 0.099095] |
| 20 | 5% | 82 | [0.050219, 0.050220] | [0.049606, 0.049607] |

Each interval encloses a fraction of the total variance. Squared error is integrated over the transect and averaged over field realizations. An average over physical distance gives the same residual fraction as rescaling the transect to $[0,1]$.

## Spectrum and truncation error

Let $a=L/\ell>0$ and define $(Kf)(x)=\int_0^1 e^{-a|x-y|} f(y)\,dy$. This exponential covariance is Matérn with $\nu=1/2$. The exact exponential-kernel eigenvalue formula and eigenfunctions appear in Cho et al., section 2.2.1, equations (33)–(34). The broader Matérn problem asks about general smoothness and asymptotic decay. Earlier work identified the order $j^{-(2\nu+1)}$ on an interval. The calculation here certifies finite ranks at specific parameter values. [Cho et al. (2013)](https://www.cfm.brown.edu/faculty/gk/PUBS/documents/Cho_Karhunen.pdf#page=4) · [Original question](https://mathoverflow.net/questions/404113) · [Prior project finding](https://lefttosolve.com/api/desk/board?problem=mo-404113)

For $g=Kf$, splitting the integral at $x$ yields $-g''+a^2 g=2af$, with $g'(0)=ag(0)$ and $g'(1)=-ag(1)$. These identities hold weakly for $L^2$ inputs. Thus $K$ is $2a$ times the inverse of the Robin operator $-d^2/dx^2+a^2$. In particular the nullspace is zero. For any nonzero Robin eigenfunction $u$ of $-d^2/dx^2$, integration by parts gives

$$
\omega^2\int_0^1 |u|^2=\int_0^1 |u'|^2+a\bigl(|u(0)|^2+|u(1)|^2\bigr)>0 .
$$

Write $u(x)=A\sin(\omega x+\delta)$, where the left boundary gives $\delta=\arctan(\omega/a)$ modulo $\pi$. The right boundary becomes $\omega+2\arctan(\omega/a)=k\pi$. This phase is continuous, strictly increasing from zero, and unbounded, so it has exactly one positive root $\omega_k$ per integer $k\ge1$. Conversely each root gives a Robin eigenfunction and a covariance eigenvalue. The eigenvalues, already in decreasing order, are

$$
\lambda_k=\frac{2a}{a^2+\omega_k^2}.
$$

The integral operator is compact, self-adjoint and positive with continuous kernel. Its trace is $\int_0^1 K(x,x)\,dx=1$ by Mercer's theorem. For a centered second-order field, the retained KL modes give integrated mean squared truncation error $R_m=1-\sum_{k=1}^m\lambda_k$. The first $m$ eigenfunctions minimize this error over $m$-dimensional linear approximation spaces. These statements need only the second moments.

## Rational certificate and independent numerical check

Run `python kl.py` from this folder. The standard-library replay encloses $\pi$ using Machin's identity. It encloses arctangent with consecutive alternating partial sums after reducing the argument to absolute value at most $1/2$. Integer bisection checks opposite strict signs at the two rational endpoints for each frequency. The eigenvalue decreases with frequency, so reversing the endpoints gives rigorous eigenvalue enclosures. The replay rounds lower endpoints down and upper endpoints up before summation and again for display. Each minimum has a verified residual above target at the preceding rank and an upper bound below target at the reported rank. [Rational certificate](kl.py)

The companion Lean file proves existence and uniqueness on each frequency branch and the order of the eigenvalue endpoints obtained from opposite phase signs. It compiles with Lean 4.33.1 and the project’s pinned Mathlib. Run `lake env lean /path/to/KL.lean` from that Mathlib project. The link from the covariance operator to the Robin equation is derived above. [Checked analytic lemmas](KL.lean)

With NumPy installed, `python kl.py --grid-check` also runs an independent matrix calculation. This midpoint check diagonalized $B_{ij}=e^{-5|i-j|/N}/N$ on 100, 200 and 400 cells. For 20 modes it reported residuals 0.049990695, 0.051306474 and 0.051633591, respectively. The 100-cell calculation would accept 20 modes for a 5% tolerance. The certified continuum interval above rules that out. A design based on observed point values or affected by measurement noise requires its own error calculation.
