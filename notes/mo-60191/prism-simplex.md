# Reflection of the boundary of a centered convex body

Roland Bacher asks how large the ratio of exterior to interior reflected boundary area can be for a convex body with centroid at the origin. **For every fixed dimension $d\ge3$, the ratio is unbounded.** The same construction gives affinely equivalent bodies with different ratios. The planar maximum is a separate question. [Original problem](https://mathoverflow.net/questions/60191/maximum-of-a-function-on-d-dimensional-convex-compact-sets)

Write $A_+(C)$ for the $(d-1)$-dimensional area of boundary points $p$ such that $-p\notin C$, and $A_-(C)$ for the area of those with $-p\in\operatorname{int}C$. Reflections landing on the boundary contribute to neither area.

## A family with unbounded ratio in each dimension $d\ge3$

Let $T$ be the equilateral triangle with vertices $(2,0),(-1,\sqrt3),(-1,-\sqrt3)$. It has centroid zero, side length $2\sqrt3$, and area $3\sqrt3$. In barycentric coordinates, reflection sends each coordinate $u_i$ to $2/3-u_i$. On each side the points whose reflection lies strictly inside form its open middle third. The other two thirds reflect outside, apart from their endpoints of subdivision. Thus $A_-(T)=2\sqrt3$ and $A_+(T)=4\sqrt3$. The region $T\setminus(-T)$ consists, up to boundary, of three disjoint corner triangles of linear scale $1/3$, so its area is $\sqrt3$.

Fix $k=d-2\ge1$ and $t>0$. The orthogonal product $C_t=T\times[-t,t]^k$ is a full-dimensional compact convex body with centroid zero. Its facets fall into two groups.

* On a triangle side times the interior of the cube the reflected cube coordinates remain interior. These facets contribute $(2t)^k A_-(T)$ and $(2t)^k A_+(T)$ to the two areas.
* On $T$ times a cube facet the reflected cube coordinates lie on the opposite facet. No point reflects into the interior. A point reflects outside precisely when its triangle coordinate lies in $T\setminus(-T)$. The $2k$ facets contribute $2k(2t)^{k-1}\sqrt3$ to the exterior area.

Intersections of distinct facets have zero $(d-1)$-area. Dividing by $(2t)^k2\sqrt3>0$ gives

$$
\rho(C_t)=2+\frac{k}{2t}.
$$

For example, a three-dimensional prism of height $1/2$ has ratio $4$. Letting $t\downarrow0$ proves unboundedness while all bodies remain in the same fixed dimension.

## The simplex value in all dimensions

For any $d$-simplex $\Delta$ with centroid zero, $d\ge2$, let

$$
B_d=\sum_{j=0}^d(-1)^j\binom dj\max(d+1-2j,0)^{d-1}.
$$

Then $A_-(\Delta)/\operatorname{Area}(\partial\Delta)=B_d/(d+1)^{d-1}$ and

$$
\rho(\Delta)=\frac{(d+1)^{d-1}}{B_d}-1.
$$

To see this, let $h=2/(d+1)$. Reflection in the centroid sends each barycentric coordinate $u_i$ to $h-u_i$. On a facet one coordinate is zero and the remaining $d$ coordinates are nonnegative with sum one. A reflected point is interior if all $d$ coordinates are less than $h$, and exterior if some coordinate exceeds $h$. The equality loci have zero facet area.

For a specified set of $j$ coordinates, the part where each exceeds $h$ has relative facet area $(1-jh)_+^{d-1}$. Indeed, after subtracting $h$ in those coordinates the remaining mass is $1-jh$, giving a translated homothetic copy of the facet if positive, a null set otherwise. Inclusion-exclusion and grouping by $j$ give the displayed formula. The facet's barycentric center has all coordinates $1/d<h$, so the denominator is positive. The same area fraction holds on *each* facet, irrespective of its shape. This proves the result for every simplex. It gives $2,3,102/23$ in dimensions $2,3,4$ respectively.

In Bacher's companion question, Henry Cohn and M. Winter describe the reflected intersection as a cube section, and Igor Pak relates it to hypersimplex volumes. The facet computation above uses this barycentric description to evaluate the boundary-area ratio. The relevant general cube-section volume formula is classical. [Companion question and answers](https://mathoverflow.net/questions/60167/what-is-the-name-of-the-polytope-sigma-cap-sigma-where-sigma-is-a-simplex) · [Marichal and Mossinghoff, *Slices, slabs, and sections of the unit hypercube*](https://combinatorialpress.com/article/ojac/vol3/Marichal_2008.pdf)
