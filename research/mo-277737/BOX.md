# Apparent eigenvalues caused by a finite computational domain

Imposing a second zero at a finite distance $L$ produces an ordinary discrete spectrum. Three independently checked calculations show how strongly the result changes as the numerical boundary moves. The table reports **wave number** $k$; the eigenvalue is $k^2$. The left endpoint selects the regular solution at zero.

| Right boundary $L$ | First $k$ | Second $k$ | Third $k$ |
|---:|---:|---:|---:|
| 10 | [0.337368885, 0.337388885] | [0.669716502, 0.669756502] | [0.996433747, 0.996473747] |
| 20 | [0.162860956, 0.162880956] | [0.325378806, 0.325398806] | [0.487298883, 0.487318883] |
| 40 | [0.079962941, 0.079982941] | [0.159913954, 0.159933954] | [0.239822920, 0.239842920] |

At a trial $k>0$, the interval integrator encloses the infinite-distance phase shift. Adding $kL$ and the explicit finite-distance tail correction encloses the unwrapped phase at $L$. A zero at $L$ has phase $j\pi$. Opposite certified signs for $\phi(L)-j\pi$ bracket that root by continuity. Sturm oscillation labels it by the number of interior zeros of the regular solution. The independent finite-difference computation uses 2,000 and 8,000 equal spatial panels with zero endpoints. All nine finer mesh estimates lie in the displayed brackets. The gamma-function reference chooses convenient trial values; sign verification uses the numerical enclosures. [Prüfer phase and error analysis](README.md)

The decrease with $L$ has a general explanation. The nonnegative potential makes the $j$th finite-box eigenvalue at least $(j\pi/L)^2$ by the variational principle. For any $0<a<L$, use the first $j$ Dirichlet sine modes on $[a,L]$, extending them by zero on $[0,a]$. Their kinetic Rayleigh quotients are at most $(j\pi/(L-a))^2$ and the potential on their support is bounded by $1/\sinh^2(a)$. Together these give an upper bound on the $j$th eigenvalue. Taking $a=2\log L$ for large $L$ shows that, for each fixed $j$, the ratio of the finite-box eigenvalue to $(j\pi/L)^2$ tends to one. Thus tracking a fixed mode index while increasing the box length drives the apparent level toward zero. It does not identify an isolated half-line bound state.

Run `python box_levels.py` with SciPy, NumPy and mpmath in this directory to check the signs and the independent meshes. [Original numerical question](https://mathoverflow.net/questions/277737/how-to-solve-this-operator-equation-numerically)
