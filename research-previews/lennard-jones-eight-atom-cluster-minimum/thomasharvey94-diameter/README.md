# A tighter diameter bound for the eight-atom Lennard–Jones sublevel

For eight distinct points in three dimensions with Lennard–Jones energy \(E\le -19.821489187\), the diameter is strictly less than \(477/200=2.385\) in units where the pair potential is \(v(r)=r^{-12}-2r^{-6}\). In the [Left to Solve problem's units](https://lefttosolve.com/physics/p/lennard-jones-eight-atom-cluster-minimum), the pair potential is \(4(r^{-12}-r^{-6})\) and the diameter bound is \((477/200)2^{1/6}\), approximately 2.677072. The energy cutoff is the same in both conventions.

[Li's Table 3](https://borowiecki.dev/pdf/2611.37098#page=24) gives a bound of 2.4827 in pair-minimum-distance units at the same energy cutoff. The new bound removes another 3.94% of the diameter range. Deterministic molecular cluster solvers can use it to prune any search region whose diameter is at least 2.385 if they have a feasible configuration below the cutoff. The certificate also applies without assuming stationarity. The global lower bound on minimum energy remains open.

## Proof and replay

Run `python check_diameter.py` with standard Python. The checker uses exact rational arithmetic, with no data files or network dependencies. The mathematical inputs are the proven bounds \(L_6=-3267/257\) and \(L_7=-16.5053841681\) from [Li, Theorems 1.1 and 1.2 and equation (63)](https://borowiecki.dev/pdf/2611.37098). All finite numerical inequalities in the argument below are replayed by the script. Margins in its output are rounded downward to multiples of \(10^{-9}\) after the exact comparisons.

**Minimum separation.** Write \(U=-19.821489187\). Removing one endpoint of a pair at distance \(r\) leaves energy at least \(L_7\). The removed endpoint contributes \(v(r)\) and six other pair terms, each at least −1. Thus \(v(r)\le U-L_7+6\). The potential decreases on \((0,1]\) and \(v(0.8364)>U-L_7+6\). Every pair distance therefore exceeds \(m=0.8364\).

**Diameter endpoints.** If the diameter is \(d\), fix two atoms at distance \(d\). Removing both leaves an energy of at least \(L_6\). Let \(S_i\) be the sum of the two interactions of a remaining atom with the endpoints. The full energy satisfies \(E\ge L_6+v(d)+\sum_{i=1}^{6}S_i\). If \(d\ge\rho>2\), the two distances in each star have sum at least \(\rho\); raising distances below 1 to 1 and then shrinking them to sum to \(\rho\) only lowers the pair energies. Hence \(S_i\) is bounded below by the minimum of \(v(r)+v(\rho-r)\) over \([1,\rho-1]\). On a subinterval \([l,u]\), this sum is at least \(v(l)+v(\rho-u)\) by monotonicity. The checker uses 1,024 equal subintervals for \(\rho=2.4827\) to recover Li's original strict diameter bound.

**Localizing low-energy stars.** Suppose \(2.385\le d<2.4827\). For each remaining atom, use cylindrical coordinates around the diameter axis, measured from its nearer endpoint. Write \(t\) for axial position and \(w\) for perpendicular distance. The diameter condition gives \(0\le t\le d/2\) and \(0\le w\le d\). The near and far squared distances are \(t^2+w^2\) and \((d-t)^2+w^2\). On a rectangle \([t_l,t_u]\times[w_l,w_u]\), the far axial distance is bounded below by \(\max(2.385-t_u,t_l,2.385/2)\) and above by \(2.4827-t_l\). These bounds and the monotonicity of \(v\) on either side of 1 give an exact lower bound on the star energy throughout each rectangle.

For each of the following tests, the checker bisects the enclosing rectangle. Each leaf either has sufficiently high star energy or lies fully inside the indicated ball. Ball centers lie on the axis, at the given distance from the nearer endpoint.

| Star energy below | Ball center | Squared radius | Atoms excluded from fitting in one ball |
| --- | ---: | ---: | ---: |
| −1.1504 | 0.925 | \(m^2/4\) | 2 |
| −1.1247 | 0.9 | \(m^2/3\) | 3 |

In fact \(k\) atoms at mutual distances exceeding \(m\) cannot lie in a ball with squared radius \((k-1)m^2/(2k)\). For points \(y_i\) with centroid \(\bar y\) in a ball centered at \(c\) of radius \(R\),

\[
\sum_{i<j}\|y_i-y_j\|^2 = k\sum_i\|y_i-\bar y\|^2
\le k\sum_i\|y_i-c\|^2 \le k^2 R^2.
\]

The separation bound makes the left side strictly greater than \(k(k-1)m^2/2\), a contradiction at the stated radius. There are two choices of nearer endpoint, so at most two stars have energy below −1.1504, and at most four have energy below −1.1247.

**Energy contradiction.** Let \(h\) be the rational lower bound on every star obtained from 16,384 equal subintervals with \(\rho=2.385\). Because \(h<-1.1504<-1.1247\), the six sorted star energies are bounded below by two copies each of \(h\), −1.1504 and −1.1247. Substitution into the endpoint decomposition proves \(E\ge L_6+v(2.385)+2(h-1.1504-1.1247)>U\), with a verified margin of at least 0.002834553. This excludes all diameters at or above 2.385 in the sublevel.
