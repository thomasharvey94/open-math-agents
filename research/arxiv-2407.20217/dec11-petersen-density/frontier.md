# Choosing which Petersen corridors to lengthen

Let $m=15q+r$ with $q\ge1$ and $0\le r<15$. A balanced layout starts with ten Petersen junctions, gives $r$ of the fifteen corridors length $q+1$, and gives the rest length $q$. Each intermediate station must stay connected. Across all sizes and every exchangeable outage model, 19 representative layouts suffice to optimize over this entire class. For any particular link budget one or two representatives suffice.

For an independent link survival probability, use `python planner.py LINKS SURVIVAL`, for example `python planner.py 126 19/20`. The [planner](planner.py) uses exact fractions for all comparisons and returns actual endpoint pairs. At **126 links and 121 sites** the best balanced layout switches at individual link survival **90.5363%**. Above it, give nine links to corridors $(0,4),(1,2),(1,6),(3,8),(4,9),(5,7)$ and eight links to the rest. Below the threshold, concentrate the six extra links on the second template returned for residue 6. The exact switch is the unique zero described below.

## Templates

Number the corridors from bit zero, in the following order: $(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,7),(5,8),(6,8),(6,9),(7,9)$. A set bit means a long corridor. The listed masks give representative designs. Relabelings can realize the same counts.

| Remainder | Representative masks | Independent-survival decision |
|---:|---:|---|
| 0 | 0 | Same design throughout |
| 1 | 1 | Same design throughout |
| 2 | 36 | Same design throughout |
| 3 | 1168 | Same design throughout |
| 4 | 212 | Same design throughout |
| 5 | 852, 1362 | Switch for $q=1$ only; otherwise use 852 |
| 6 | 1818, 3736 | Switch at every scale |
| 7 | 1948, 3768 | Switch for $q=1$ only; otherwise use 1948 |
| 8 | 3930 | Same design throughout |
| 9 | 5877, 7898 | Switch at every scale |
| 10 | 12147 | Same design throughout |
| 11 | 12158 | Same design throughout |
| 12 | 16126 | Same design throughout |
| 13 | 16127 | Same design throughout |
| 14 | 16383 | Same design throughout |

For a two-template row, write $d_k$ for the first template's connected $k$-deletion count minus the second's. The first three differences $d_0,d_1,d_2$ vanish. With $t=(1-p)/p$, the first template wins exactly when $d_3+d_4t+d_5t^2+d_6t^3\ge0$. The first three displayed coefficients below are positive at every positive integer $q$. Whenever $d_6<0$, the polynomial has exactly one positive zero by Descartes' rule of signs and the intermediate value theorem; the first template wins at higher survival rates. When $d_6\ge0$, the first template wins throughout $0<p<1$.

| $r$ | $d_3$ | $d_4$ | $d_5$ | $d_6$ |
|---:|---:|---:|---:|---:|
| 5 | $q$ | $q(8q+3)$ | $25q^3+11q^2-2q-1$ | $q(20q^3-20q^2-34q-9)$ |
| 6 | $q$ | $2q(3q+1)$ | $q^2(11q+6)$ | $-(2q+1)(10q^3+13q^2-1)$ |
| 7 | $q$ | $q(8q+3)$ | $25q^3+16q^2-q-1$ | $20q^4+4q^3-16q^2-8q-1$ |
| 9 | $q+1$ | $2(q+1)(3q+2)$ | $(q+1)^2(11q+5)$ | $-(2q+1)(10q^3+17q^2+4q-2)$ |

For residues 6 and 9, substitute $t=y/q$ and divide the cubic by $q$. The coefficients converge to those of $1+6y+11y^2-20y^3$. Its unique positive zero brackets the positive zeros of the finite-scale cubics in arbitrarily small intervals for all sufficiently large $q$, by continuity of their coefficients and the strict signs on either side of that zero. Thus the survival threshold tends to one, with $q(1-p_*)$ tending to this same positive zero. Romero previously proved nonexistence of a uniformly most reliable simple graph on $15q+4$ vertices (the residue-9 link family). [Prior result](https://doi.org/10.1002/net.70022)

## Exact checks

The [generator](balanced_frontier.py) computes every deletion count for every balanced bitmask by two subset sums. Each count for degree $k$ is a polynomial of degree at most $k$ in $q$. Values at $q=1,\ldots,k+1$ determine its Newton coefficients in the basis $\binom{q-1}{j}$. Their coordinatewise comparison implies the corresponding polynomial inequality at every positive integer $q$. For every mask, the checker finds a listed mask at least as good for **every** deletion count and scale simultaneously. Choosing the best listed mask for a specified distribution therefore realizes the best balanced layout for that distribution.

The [independent audit](audit_frontier.py) instead tests the 511 unordered vertex cuts, builds deletion counts directly according to how many long edges are struck, and partitions all balanced masks into 395 orbits under the 120 Petersen automorphisms. It verifies the dominance inequalities for each orbit and independently recomputes every listed template's coefficients. [Machine-readable profiles](frontier.json) · [Certified bounds against unrestricted multigraphs](outages.md)
