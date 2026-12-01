# Moments of the Hölder norm on a time interval

Let $X$ be a process with almost surely continuous paths in a metric space. Suppose its pairwise distances are measurable and, for $s,t\in[0,1]$,

$$
\mathbb E\,d(X_s,X_t)^p\le K|s-t|^{1+\beta}.
$$

For any real $p>0$ and $0<\gamma<\beta/p$, let $H_\gamma$ be the supremum of $d(X_s,X_t)/|s-t|^\gamma$ over distinct $s,t$ in the interval. With $r=2^{-\gamma}$ and $C_\gamma=(1+2/(1-r))/r$, one has

$$
\mathbb E H_\gamma^p\le L,\qquad
L=\frac{C_\gamma^p K}{1-2^{\gamma p-\beta}}.
$$

For a fixed base point $y$ with measurable distances $d(X_t,y)$, set $N_\gamma=\sup_t d(X_t,y)+H_\gamma$. If $\mathbb E d(X_0,y)^p\le M$, then $\mathbb E N_\gamma^p\le 3^p(M+L)$. Taking $y=0$ gives the usual full Hölder norm for a normed-space-valued process. A random constant path $X_t=Z$ has zero increments and full norm $\|Z\|$, so the initial-value hypothesis matters.

## Proof

At level $n$, write $J_{n,k}=d(X_{k/2^n},X_{(k+1)/2^n})$, $0\le k<2^n$, and set $D=\sum_{n,k}r^{-np}J_{n,k}^p$. Tonelli's theorem and the increment estimate give

$$
\mathbb E D\le K\sum_{n=0}^\infty 2^{n(\gamma p-\beta)}.
$$

On a continuous path with $D<\infty$, every level-$n$ edge has length at most $A r^n$, where $A=D^{1/p}$. For $s<t$, choose $n$ with $2^{-n-1}\le t-s\le 2^{-n}$. Rounding $s,t$ down to the level-$n$ grid gives identical or adjacent points. Each time is joined to its rounded grid point by successive refinements, with total oscillation at most $Ar^n/(1-r)$. Hence $d(X_s,X_t)\le (1+2/(1-r))Ar^n\le C_\gamma A(t-s)^\gamma$. Raising to $p$ and integrating proves the estimate, including the range $0<p<1$.

For a continuous path the quotient is continuous away from the diagonal. Thus the full pairwise supremum equals the countable supremum over dyadic pairs. The radius $\sup_t d(X_t,y)$ likewise equals its dyadic supremum. Both random variables are measurable in the completed probability space. Finally $\sup_t d(X_t,y)\le d(X_0,y)+H_\gamma$ on the unit interval, so $N_\gamma\le3\max(d(X_0,y),H_\gamma)$.

## Relation to the question

warsaga asks how to obtain moments of the Hölder norm, with a stochastic PDE as a possible application. For an equation whose solution takes values in a function space, one can apply the estimate in that space after proving suitable increment and initial-value estimates. Thomas Kojar's answer discusses how the semigroup in a linear stochastic equation supplies such estimates. [MathOverflow question and answer](https://mathoverflow.net/questions/95656/moment-bounds-on-h%C3%B6lder-norms-of-stochastic-processes)

The general quantitative Kolmogorov–Chentsov theorem is established. Theorem 1.1 of Volker Krätschmer and Mikhail Urusov treats more general parameter spaces and includes a continuous modification result for complete target spaces. This Lean proof supplies explicit constants for the one-parameter interval, handles an already continuous version, and checks measurability of the full seminorm and the base-point norm. [Krätschmer and Urusov, Journal of Theoretical Probability 36 (2023), 1454–1486](https://doi.org/10.1007/s10959-022-01207-8)

## Brownian motion

For a real Brownian motion on a complete probability space, the full temporal Hölder norm on [0,1] has every positive moment at every exponent strictly between 0 and 1/2. The separate Lean file derives the increment law from Mathlib's Brownian-motion definition. An increment over a distance d is a standard Gaussian scaled by the square root of d. Its p-th absolute moment is therefore the p-th standard Gaussian moment times d raised to p/2. For a requested moment a, choose p at least a with p(1/2−γ)>1. The interval estimate gives the p-th full-norm moment, and the bound xᵃ≤1+xᵖ gives the requested moment. Brownian motion starts at zero almost surely.
