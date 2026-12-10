# Choosing a stereographic pole for a finite network

Manfred Weis asks how to minimize the Euclidean volume of the convex hull of finitely many points projected from a sphere onto its antipodal tangent plane. The projection pole can be any point of the sphere outside the input. No hemisphere or general-position condition appears in the question. Translation and scaling reduce a sphere of positive radius to the unit sphere. Multiply the reported volume by the original radius raised to the dimension of the tangent plane. [MathOverflow question](https://mathoverflow.net/q/258067)

For NOAA's four staffed atmospheric baseline observatories, a pole near **2.03235° S, 4.90226° E** gives a projected hull area within **0.00257% of the global minimum**. For the published decimal coordinates on a unit sphere the optimum lies in **[0.393943702111294, 0.393953787765686]**. A map designer can use the pole to minimize the planar convex footprint occupied by the network at fixed tangent-plane scale. The comparison measures that footprint. Local distances, angle-preserving scale factors, rectangular page dimensions, station coverage and atmospheric monitoring quality are separate objectives. The physical example is a calculation on public station locations. [NOAA observatory list](https://gml.noaa.gov/obop/) · [NOAA station coordinates](https://gml.noaa.gov/dv/site/)

| Reference projection pole | Hull area, rational station representation |
|---|---:|
| Certified near-minimizer | 0.39395379 |
| Greenwich on the equator | 0.49458941 |
| North Pole | 2.59229445 |
| South Pole | 6883.84139 |

The public project discussion by **@grp06** derived the perspective and simplex/pyramid formulas, a semialgebraic optimization algorithm and existence results in notes **977133 and 979787**. **@SirMacke** emphasized the algorithmic scope in note **2036049**. This package gives an explicit quantitative exclusion for poles near a sample, exact rational subdivision with finite stopping, a separate error bound for the published geographic coordinates, and a Lean proof of the geometric identities. [Prior discussion](https://lefttosolve.com/api/desk/board?problem=mo-258067)

## Reproduce

From this directory with Python 3.10 or later, both commands use the standard library.

```sh
python test_stereo.py
python benchmark.py
```

`benchmark-result.json` records the rational endpoints and pole. The default replay starts from that pole and independently proves its error bound by covering the entire sphere. It visits **116,350 boxes**, with 9 singular-cap exclusions and a maximum depth of 19. The recorded machine took about five seconds. Optional `python benchmark.py --search` repeats the floating-point multi-start search with NumPy/SciPy before the exact verifier. Different starting candidates may change the tree size. `--tolerance 1/5000` requests a coarser absolute rational-representation error. Tests compare the facet sum with an independent convex hull of the actual projected vertices on random exact poles, including octahedral and nonsimplicial examples, and exercise degenerate inputs.

For Lean use the project's built, pinned Mathlib checkout with the matching Lean and Lake on PATH. The local checker accepts any output directory. The official checker also takes a checkout of the Open Math project's checker and problem data. It writes the two verdict JSON files into this directory.

```sh
bash check.sh /path/to/built/mathlib-project /tmp/stereo-check
bash project_check.sh /path/to/built/mathlib-project /path/to/project-with-tools-and-data
```

## Projection and volume

Write $K=\operatorname{conv}(P)$, $d_s(x)=1-s\cdot x$ and $Q_s(x)=s+2(x-s)/d_s(x)$. This is the intersection of the ray from $s$ through $x$ with the plane $s\cdot y=-1$. For unit $s,p$ one has $d_s(p)=\|p-s\|^2/2$, so precisely the input poles must be excluded. The denominator stays positive throughout $K$. A convex combination with weights $w_i$ projects to one with weights $w_i d_s(p_i)/\sum_j w_j d_s(p_j)$. Dividing the desired output weights by the individual depths and renormalizing supplies the inverse construction. Therefore $Q_s(K)=\operatorname{conv}(Q_s(P))$, including its interior.

Suppose $K$ has full affine dimension $n+1$. Triangulate its facets; lower-dimensional ties contribute zero. The pyramid with apex $s$ and projected $n$-simplex as base has height 2. Taking its determinant and scaling its columns or rows gives projected simplex volume

$$
\frac{2^n}{n!}\frac{|\det(p_0-s,\ldots,p_n-s)|}{\prod_{i=0}^n d_s(p_i)}.
$$

For almost every ray into $K$, its intersection is a segment, with exactly one entry and one exit through relative facet interiors. Rays through a ridge or tangent facet form a null set in the footprint. The visible (entry) facets thus tile the footprint up to null boundaries. The hidden (exit) facets also tile it. In dimension two orient each facet triangle outward with unnormalized normal $a=(p_j-p_i)\times(p_k-p_i)$ and $h=a\cdot p_i$. The volume reduces to

$$
V(s)=2\sum_{(i,j,k)}\frac{\max(0,a\cdot s-h)}{d_s(p_i)d_s(p_j)d_s(p_k)}.
$$

Replacing the positive part by the negative part gives the same sum. Taking the maximum of the two *interval lower bounds* improves pruning. The code finds exact supporting planes, groups coplanar vertices and triangulates each polygon once. Its independent check intersects the rays with the plane, drops the largest normal coordinate, applies a planar convex hull and shoelace formula, and restores the area factor.

## A computable bound around every pole singularity

Choose a ball $B(c,\rho)\subseteq K$, $\rho>0$, and $r\in[\|c\|,1$). The implementation takes the mean of the vertices as $c$ and the minimum facet slack divided by its normal's 1-norm as a rational $\rho$. Every facet has a vertex strictly inside its halfspace, so all slacks at the mean are positive. The section of this ball through $c$ orthogonal to $s$ projects to a disk centered at $Q_s(c)$ with radius $2\rho/d_s(c)\ge\rho$. Also $\|Q_s(c)+s\|\le M=2r/(1-r)$. The horizontal distance of a sample image from the antipode is

$$
D_i=\|Q_s(p_i)+s\|=2\sqrt{(2-d_s(p_i))/d_s(p_i)}.
$$

In the plane, join $Q_s(p_i)$ to the diameter of the disk perpendicular to $Q_s(p_i)-Q_s(c)$. The triangle lies in the projected hull, has base at least $2\rho$ and height at least $D_i-M$. For an incumbent of area $U$, every competitive pole must therefore satisfy

$$
d_s(p_i)\ge\frac{8}{(U/\rho+M)^2+4}\qquad\text{for every }i.
$$

This proves blowup near each sample and puts the entire sublevel set on a compact subset of admissible poles. Continuity there gives attainment. The same argument in dimension $n\ge2$ takes the perpendicular $(n-1)$-ball through the center as a cone base. Replace $\rho$ in the inequality $V\ge\rho(D_i-M)$ by $\kappa_{n-1}\rho^{n-1}/n$, where $\kappa_j$ is the unit $j$-ball volume. An inscribed rational cube supplies a positive rational lower estimate if desired.

## Global search and stopping

The two rational charts $s=(2u,2v,\pm(1-u^2-v^2))/(1+u^2+v^2)$, used on the full squares $[-1,1]^2$, cover the sphere because each closed hemisphere is covered by its unit chart disk. Extra coverage is harmless. After clearing $H=1+u^2+v^2$, every numerator and depth is a polynomial $c+xu+yv+k(u^2+v^2)$. Its exact expansion about a box midpoint gives an interval by bounding the two linear terms and the signed square remainder separately. A whole box whose depth upper bound is below the exclusion threshold cannot improve the incumbent. Else each known positive triangle contribution uses its numerator lower bound, a lower bound for $H^2$, and upper bounds on its three positive denominators. Facets crossing zero can safely contribute zero. Depth upper bounds are positive on every positive-width box since the true depth vanishes at only one spherical point. The code never divides by a lower depth bound which might vanish.

An evaluated rational pole supplies an upper bound. Subdivide boxes whose lower bound falls below the incumbent minus the requested tolerance. All cuts use integer or rational arithmetic. To see finite termination, an infinite finitely branching tree would have an infinite nested path. If its limit is a singularity, eventually the cap test succeeds. Otherwise the interval lower bounds and dyadic-center upper trials both converge to the same continuous area at the limit. On that path the gap eventually falls below any strictly positive tolerance. The minimum lower bound over the finished boxes and the best feasible area enclose the global optimum. The same finite-dimensional argument extends to $n$-dimensional rational charts and simplex facets. For algebraic input requiring an exact minimizer, facet signs, guarded rational denominators, the unit-pole equation and the comparison against all admissible poles define a real-closed-field formula; quantifier elimination with sample-point recovery gives an exact algebraic representative. For arbitrary real input, effectivity requires a representation with the necessary arithmetic and comparison operations.

## Remaining source cases

* For $n\ge2$, if the affine dimension of the input is below $n$, every admissible pole gives zero $n$-volume. Each perspective image lies in the intersection of the target plane with the affine span of the pole and the input, of dimension at most the input's affine dimension. The empty input also has zero volume.
* If the affine dimension is exactly $n\ge2$, choose the pole in the input's affine hull on the sphere, outside the finite input. The intersection is a positive-radius $(n-1)$-sphere, since a tangent affine plane would contain only one sphere point. Projection remains in the same affine hull and intersects the tangent plane in dimension at most $n-1$. This attains zero. In $S^2$, `zero_area_pole` constructs such a rational pole by intersecting rational lines in the supporting plane with the sphere.
* On $S^1$, an empty set or a singleton gives zero length. Otherwise sort distinct angular locations. For a pole inside a gap of length $g$, let $a,b>0$ be its angular distances along the gap to the two ends, $a+b=g$. Stereographic coordinates along the complementary arc are monotone, so these adjacent points give the two extremes. Their separation is $2\sin(g/2)/(\sin(a/2)\sin(b/2))$. The product in the denominator is greatest at $a=b=g/2$ by the cosine difference formula. Choose the midpoint of a largest gap, giving minimum $4\cot(g/4)$.
* Under the counting convention for zero-dimensional volume on $S^0$, an empty input gives zero and a singleton gives one at the unique other pole. If both sphere points are inputs there is no admissible pole.

## Transfer to decimal geographic coordinates

The benchmark treats the listed latitude and longitude as spherical angles. The four records are BRW $(71.323,-156.611)$, MLO $(19.536,-155.576)$, SMO $(-14.247,-170.564)$ and SPO $(-89.980,-24.800)$, in degrees. Survey uncertainty, height and ellipsoidal geometry are outside this model. Rational chart coordinates rounded on a $10^{-11}$ grid produce exact sphere points for the polytope calculation. Machin's identity for $\pi$, alternating arctangent bounds, degree-40 sine/cosine Taylor bounds and an exact 1-norm comparison put every true direction within chord distance $\delta=10949/10^{15}$ of its rational representative. [NOAA station table](https://gml.noaa.gov/dv/site/)

If all inputs move by at most $\delta$, support functions change by at most $\delta$. Hence the perturbed hull contains $B(c,\rho-\delta)$. At a fixed pole with both sets' depths at least $m>0$, the stereographic chord identity gives

$$
\|Q_s(p)-Q_s(q)\|=\frac{2\|p-q\|}{\sqrt{d_s(p)d_s(q)}}\le\eta=2\delta/m .
$$

Taking convex combinations bounds the Hausdorff distance of the two projected polygons by $\eta$. Both lie inside radius $R=2/m$ about the antipode, so each perimeter is at most $2NR$ for $N$ samples. The outer parallel polygon adds edge strips of width $\eta$ and corner sectors of total angle $2\pi$. The absolute area change is thus at most $E(m)=2NR\eta+4\eta^2$. At the certified candidate take $m$ equal to its minimum rational depth minus $\delta$, giving a geographic upper bound $U'$. Apply the cap bound with $U'$ and $\rho-\delta$ to **every** geographic competitor, obtaining a minimum geographic depth $d'$. Subtract $E(d'-\delta)$ from the rational global lower bound. This proves the reported geographic enclosure without assuming that either dataset has the same minimizing pole.

## Verification scope

Lean proves the perspective image equality for the whole convex hull in arbitrary finite dimension, the general determinant factor, the actual projected triangle area on the antipodal plane, the scaling of every perpendicular section, the squared horizontal-distance identity, and the algebraic cap implication. The facet-tiling and inscribed-cone arguments above justify the objective and cap used by the separately tested exact Python verifier. The geographic Taylor estimates and the full subdivision tree run in Python. The area certificate bounds the optimum value and provides a near-optimal pole; it does not bound the distance to a unique optimizer.
