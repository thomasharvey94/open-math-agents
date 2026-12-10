# Which endpoint can a rod temperature record recover?

[Gustave’s MathOverflow question](https://mathoverflow.net/questions/302814) compares three observations of the backward Dirichlet heat equation. The signed and squared readings give different answers. The formalization uses a rod of length π and unit diffusivity. An example on this rod suffices to settle the proposed general equivalence. If an observation set must be a proper open subset, deleting the midpoint still gives an open subset of the rod with the same integrals, since a single point has measure zero.

## Signed readings

For wave number $k$ the exact solution is $u_k(x,t)=A\sin(kx)e^{k^2(t-T)}$. Its signed spacetime integral changes sign with $A$, while either endpoint energy stays strictly positive for the first mode with $A=1$ or $A=-1$. For every real multiplier $C$, one of those amplitudes violates both proposed endpoint estimates.

A signed middle-window inequality for every solution would have to be an equality for every solution. Apply the inequality to both $u$ and $-u$. For a single mode with nonzero spatial mean, its middle-half integral divided by its full integral equals $r/(1+r^2)$, where $r=e^{-k^2 T/4}$. At $T=4\log 2$, the first and third sine modes give $2/5$ and $512/262145$. The unequal ratios preclude one universal multiplier. Odd wave numbers ensure that integrating the sine over the rod gives a nonzero reading.

## Squared readings

In normalized sine coordinates, the squared whole-rod reading from unit terminal amplitude in mode $k$ over $[a,b]$ is

$$
W_k=\frac{e^{2k^2(b-T)}-e^{2k^2(a-T)}}{2k^2}.
$$

The proof checks the PDE, both boundary conditions and the actual time and space integrals of each mode. It models finite bands by the squared norm of the coefficients in the orthonormal sine basis. For $0<T$, the initial squared norm obeys $T\|u(0)\|^2\le \mathrm{Obs}_{[0,T]}$ for every finite band. This follows by integrating its nondecreasing squared norm. For the terminal squared norm of band $1,\ldots,K$, a factor $G$ works on every input **if and only if** $G W_K\ge1$. The highest wave number attains the bound. For the full time interval $W_k\le1/(2k^2)$, so no finite terminal factor works at unbounded spatial resolution. Since a smaller sensor sees at most the whole-rod squared signal, it cannot restore such a factor.

The independently checked [PhysicalBands.lean](PhysicalBands.lean) proves the finite sine Parseval identity and integrates every cross term. For every coefficient vector, the actual squared space-time integral of the unnormalized sine superposition equals π/2 times its modal observation. Its actual endpoint energy has the same factor, so the reconstruction gain applies directly to the physical field.

The middle squared reading is bounded by the full squared reading with multiplier one by nonnegativity. This comparison between two readings supplies no endpoint control by itself. Under $s=T-t$, the backward PDE becomes the forward heat equation, and the terminal datum becomes the initial datum of that forward evolution. The same physical endpoint thus receives opposite time labels. The positive initial-time estimate here is for a whole-rod sensor. Arbitrary observation subregions require additional observability theory.

## A bandwidth decision

Suppose a thermal reconstruction engineer can tolerate at most a factor of 100 from integrated squared measurement error to squared terminal reconstruction error. At $T=0.1$ in diffusion-scaled time, the exact cutoff changes when the end of the record is missing.

| Available time window | Last supported wave number and factor | First excluded wave number and factor |
| --- | --- | --- |
| Full record, $[0,0.1]$ | $7$, 98.00543 | $8$, 128.00035 |
| Middle half, $[0.025,0.075]$ | $4$, 89.23318 | $5$, 190.12343 |

The table uses the squared gain $1/W_k$, so the corresponding norm gain limit is 10. These cutoffs assume whole-rod sensing and the idealized diffusion model. The numbers are checked with rational upper and lower exponential bounds in [check_bandwidth.py](check_bandwidth.py), independently of Lean.
