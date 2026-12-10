# Which initial temperatures meet the weighted sine-mesh condition?

[MathOverflow 250904](https://mathoverflow.net/questions/250904) asks for a class of initial temperatures satisfying a uniform weighted condition in a two-dimensional heat-splitting calculation. For values sampled at cell midpoints, the simplified condition in the question is equivalent to finiteness of a specific anisotropic continuum sine energy. The mesh energies converge to that continuum energy. The unsquared sine symbol printed earlier in the question has a different limit and makes the condition impossible for a nonzero continuous initial temperature under the same sampling rule.

## The condition on the initial temperature

For a continuous $f$ on the unit square, let its continuum sine coefficients be

$$
a_{pq}=4\int_0^1\int_0^1 f(x,y)\sin(p\pi x)\sin(q\pi y)\,dx\,dy,\qquad p,q\ge1.
$$

For a grid with $N$ points in each direction, use $x_k=(2k-1)/(2N)$, $1\le k\le N$, and let $b_{ij}^{(N)}$ be the coefficients of the samples in the unnormalized product-sine basis in the question. Set

$$
w(p,q)=q^4(p^2+q^2)^3,\quad
E(f)=\sum_{p,q\ge1} w(p,q)|a_{pq}|^2,\quad
E_N=\sum_{i,j=1}^N w(i,j)|b_{ij}^{(N)}|^2.
$$

Then

$$
\sup_N E_N<\infty\ \Longleftrightarrow\ E(f)<\infty.
$$

When finite, $E_N\to E(f)$ and $E_N\le25E(f)$ for all $N$. This statement uses point samples at the specified midpoints. A finite-element projection or a different sampling rule requires its corresponding coefficient map.

The energy is an anisotropic derivative condition on the odd reflection in both coordinates, extended with period two. Expand the weight as

$$
p^6q^4+3p^4q^6+3p^2q^8+q^{10}.
$$

By Parseval on the period-two square these are the four squared derivative norms of orders $(3,2),(2,3),(1,4),(0,5)$, with coefficients $1,3,3,1$ and the common factor $\pi^{-10}$ when the norm integrates against ordinary area measure over a square of side two. Interpret derivatives weakly. For example $a_{p1}=p^{-4}$ and all other coefficients zero has finite energy, since its summands are of order $p^{-2}$. Its fifth derivative entirely in $x$ is outside $L^2$. The condition also restricts boundary compatibility. A function can be smooth on the closed square and vanish at the boundary while its odd reflection still has a jump in a second derivative.

## Why sampling preserves the criterion

The midpoint samples of $\sin(p\pi x)$ vanish for $p\equiv0\pmod{2N}$. Otherwise write $p=2N m+r$ with $1\le r<2N$. The samples equal $(-1)^m$ times those of mode $\min(r,2N-r)$ because $2N\pi x_k=(2k-1)\pi$. The folded mode $N$ is a single Nyquist class. Distinct folded modes are orthogonal on the sample points, with squared norm $N/2$ for $i<N$ and $N$ for $i=N$. One can check the orthogonality by writing products of sines as differences of cosines and summing finite geometric series. Applying the one-dimensional folding in both coordinates gives the exact signed sums for $b_{ij}^{(N)}$.

For each folding class of $i$, the original frequencies $p$ satisfy $p\ge i$ and there is at most one in each block $[mN,(m+1)N)$, $m\ge0$. The analogous facts hold for the $q$ class of $j$. If $p$ lies in block $m\ge1$, then $p\ge mN$ and $i^2+j^2\le2N^2$. If $p$ lies in the zeroth block, monotonicity bounds the ratio by one in that factor. Hence

$$
\frac{w(i,j)}{w(p,q)}
\le \left(\frac{j}{q}\right)^4
\begin{cases}
1 & p<N,\\
8m^{-6} & mN\le p < (m+1)N,\quad m\ge1 .
\end{cases}
$$

For $q$ in block $\ell\ge1$, the first factor is at most $\ell^{-4}$. The sum of the ratios over a whole alias class is therefore at most

$$
\left(1+8\sum_{m\ge1}m^{-6}\right)
\left(1+\sum_{\ell\ge1}\ell^{-4}\right)
\le (1+8\cdot6/5)(1+4/3)<25.
$$

The last inequality uses the integral comparison of decreasing positive functions. Weighted Cauchy–Schwarz now bounds the squared signed sum in each output class. Summing over the disjoint classes gives the stated $E_N$ bound.

If $E(f)<\infty$, absolute summability follows from Cauchy–Schwarz and $\sum w(p,q)^{-1}\le\sum p^{-6}q^{-4}<\infty$. Uniform convergence of the sine series then identifies its sum with the continuous $f$ by completeness in $L^2$. The same alias calculation applies to the full series by truncation. The folding operators have uniformly bounded weighted $\ell^2$ norm and act identically on a fixed finitely supported array once $N$ covers its indices. Approximation by such arrays proves convergence in weighted $\ell^2$, treating the mesh coefficients as zero past $N$ in either dimension. In the other direction, each fixed $b_{ij}^{(N)}$ tends to $a_{ij}$ by the midpoint Riemann sum. A bound on all mesh energies therefore bounds each finite rectangle of continuum coefficients, and then the full sum.

## The second difference symbol and the two formulas in the question

For the one-dimensional cell-centered negative second difference with zero Dirichlet face values, use ghost values $u_0=-u_1$ and $u_{N+1}=-u_N$. The midpoint sine modes satisfy these ghost conditions. Adding the two shifted sine values shows that the eigenvalue is $\lambda_k=4N^2\sin^2(k\pi/(2N))$. On $1\le k\le N$,

$$
4k^2\le\lambda_k\le\pi^2 k^2.
$$

Consequently replacing $j^4(i^2+j^2)^3$ by the heat-operator weight $\lambda_j^2(\lambda_i+\lambda_j)^3$ changes the criterion only by fixed factors. In contrast, the text also gives $\lambda_k\sim 2N^2\sin(k\pi/(2N))$ without squaring. For this symbol at fixed $k$, the magnitude grows as $\pi kN$. A nonzero fixed coefficient then contributes a positive multiple of $N^5$ to the energy, so the literal unsquared-symbol condition fails for every nonzero continuous $f$. More generally this conclusion holds under the uniform lower comparison implicit in an asymptotically equivalent symbol. [Strang, midpoint second-difference eigenvectors](https://doi.org/10.1137/S0036144598336745)

## Reproducible heat calculation

For the compatible initial field $\sin(\pi x)[\sin(\pi y)+\tfrac14\sin(3\pi y)]$, the simplified energy is exactly $8+81000/16=5070.5$ on every resolving mesh. The contrasting smooth field $\sin(\pi x)y(1-y)$ has the continuum sine coefficients $a_{1q}=4(1-(-1)^q)/(q\pi)^3$. Its energy diverges. On each midpoint grid the coefficient for an odd $j\le N/2$ keeps a fixed fraction of $a_{1j}$: the total magnitude of the signed aliases other than $j$ is at most $(8/\pi^3)N^{-3}\sum_{m\ge1}m^{-3}$, whereas $a_{1j}\ge(8/\pi^3)8N^{-3}$. For every $j\le N$ the same estimate gives an upper bound of a constant times $j^{-3}$. Summing the weighted odd coefficients gives $E_N$ of order $N^5$, explaining the roughly 32-fold increases as the mesh doubles.

| Midpoints per direction | Compatible energy | Incompatible energy | Incompatible after diffusion | Compatible with unsquared symbol |
|---:|---:|---:|---:|---:|
| 16 | 5,070.5 | 1.432 × 10⁴ | 82.2692 | 1.4304 × 10⁵ |
| 32 | 5,070.5 | 4.714 × 10⁵ | 31.3841 | 4.7614 × 10⁶ |
| 64 | 5,070.5 | 1.520 × 10⁷ | 28.5296 | 1.5388 × 10⁸ |
| 128 | 5,070.5 | 4.873 × 10⁸ | 27.9282 | 4.9362 × 10⁹ |
| 256 | 5,070.5 | 1.560 × 10¹⁰ | 27.7833 | 1.5806 × 10¹¹ |

The illustrative tolerance $E_N<10^4$ accepts the compatible field and rejects the incompatible field on these grids. If a physical diffusion interval is part of the proposed initialization, using a fixed dimensionless diffusivity-time $\tau=\kappa t/L^2=0.003$ brings the incompatible field below that tolerance in this replay. The interval changes the starting field and should be justified by the model. Any positive continuum heat time makes the energy finite for square-integrable input: with $s=p^2+q^2$ the weighted multiplier is at most $s^5 e^{-2\pi^2\tau s}\le [5/(2e\pi^2\tau)]^5$. Replacing $\pi^2$ by $4$ gives the corresponding finite-mesh bound for the cell-centered symbol. The tolerance on this diagnostic is independent of a time-step stability limit for a particular splitting algorithm.

The benchmark uses manufactured initial data. It compares the product of two exact directional heat steps in the midpoint sine basis with an independent sparse finite-difference matrix exponential. The maximum difference on the three tested meshes was below $3\times10^{-16}$. It also checks exact folding on a set of frequencies extending seven times beyond the retained range. The last table column scales the unsquared symbol by $\pi^{-2}$ per eigenvalue to put it in the same weight units as the other columns.

## Replay and formal scope

With NumPy and SciPy installed, run from this directory:

```bash
python benchmark/heat_mesh.py
bash formal/check.sh /path/to/pinned-project
bash formal/project_check.sh /path/to/pinned-project /path/to/checker-with-catalog
```

Lean proves the exact midpoint sine period/reflection identities, the second-difference identity with the squared symbol, monotonicity and the high-frequency block bound for the anisotropic weight, and the finite weighted alias estimate. The written proof bounds the reciprocal alias-class sums and uses Fourier completeness and midpoint Riemann sums to obtain the continuum characterization. The benchmark checks the modeled heat evolution and the numerical weight comparison.
