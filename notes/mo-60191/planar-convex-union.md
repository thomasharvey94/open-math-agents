# A planar upper bound when the union with the reflection is convex

Let $C$ be a planar convex body with centroid zero. If $Q=C\cup(-C)$ is convex, then Bacher's reflection ratio satisfies $\rho(C)\le2$, including when the two boundaries share arcs of positive length. The bound applies, for example, to corner cuts of a centrally symmetric polygon when the removed regions and their antipodes have disjoint interiors. The argument below gives the inequality for every directional projection of the boundary lengths. [Bacher's question](https://mathoverflow.net/questions/60191/maximum-of-a-function-on-d-dimensional-convex-compact-sets)

Choose a horizontal coordinate $x$, reversing it if necessary so that the projection of $C$ is $[-a,c]$ with $c\ge a>0$. Put $\delta=c-a$. The centroid inclusion $-C/2\subseteq C$ gives $\delta\le a$. When $c=a$, the union's convexity forces the two vertical fibers to intersect for every $|x|\le a$. The two boundaries then have equal projected exterior and interior lengths, since at each mismatch the higher of the two upper endpoints contributes to the exterior and the lower to the interior upon reflection, and likewise for the lower endpoints. We may therefore assume $\delta>0$.

Write $L$ for the length of the interior-reflected portion measured with $|dx|$. For $-a<x<a$ the two vertical intervals of $C$ and $-C$ overlap with positive length. Indeed, their union is the interval $Q_x$, so they intersect. The intersection body contains the origin in its interior, and its projection consequently has positive-width fibers throughout the interior of its projection interval. At $x=-a$ the interval of $C$ is contained in that of $-C$ by continuity from the left, where $Q=-C$. At $a$ the reverse inclusion holds.

Consider the positive *upper* gaps where the upper endpoint of $C$ exceeds that of $-C$, and the positive *lower* gaps where its lower endpoint lies below that of $-C$. Their component intervals in $(-a,a)$, with widths counted separately on the two sides, have total width $L$. On each such interval the outer graph is in the boundary of $C$, and reflection of the inner graph is in its interior-reflected boundary. For $a<x<c$ both endpoints of the fiber of $C$ are exterior-reflected. Thus the exterior-reflected boundary measured with $|dx|$ has length $L+2\delta$. It suffices to show $L\ge2\delta$.

Let $U,V$ be the upper and lower boundaries of $Q$, and let $W=U-V$ be its width. Because $Q=-Q$, $V(x)=-U(-x)$. On $[-a,a]$ all slopes of either outer graph lie in one interval of length

$$
D=U'(-a+)-U'(a-)=-W'(a-)\ge0.
$$

These one-sided derivatives are finite since $a<c$. Concavity of $W$ gives $W(a)\ge D\delta$. The right tip $a<x<c$ is contained in $C\setminus(-C)$ and has area at least $\delta W(a)/2$, by comparison with the line joining its endpoint widths. Its positive first moment in $x$ is strictly greater than $a\delta W(a)/2$.

An ordinary gap is one which closes at both ends of its component interval $[l,u]$. On an upper gap the outer graph is $U$ and the inner graph is concave, lying above the chord through their common endpoints. An ordinary gap of width $\ell=u-l$ therefore has area at most $D\ell^2/8$. Indeed, writing $m=(l+u)/2$, the area between $U$ and its chord equals $\int_l^u(m-s)U'(s)\,ds$. Subtracting the minimum slope from the integrand's derivative factor leaves a factor between $0$ and $D$, which gives the stated bound. The same argument with vertical coordinates reversed applies on a lower gap.

Suppose $L<2\delta$. First assume every gap meeting $x<0$ closes at both ends. Its negative first moment in absolute value is at most $a$ times its area. All such gaps together have negative first moment at most

$$
\frac{aD}{8}\sum\ell^2\le\frac{aD L^2}{8}\le\frac{a\delta W(a)}2.
$$

This is less than the positive first moment of the right tip. But $C\setminus(-C)$ has zero first moment, because $C$ has centroid zero and $C\cap(-C)$ is centrally symmetric.

It remains to allow a gap meeting $x<0$ which stays open at $x=a$. It starts at $-w$ for some $w>0$ and consumes $a+w$ of $L$. Since $L<2\delta\le2a$, there is at most one. Moreover $w<2\delta-a\le\delta$, and all other gaps together have widths totaling less than $\delta$. Their negative first moment is at most $aD\delta^2/8\le a\delta W(a)/8$.

On the exceptional gap the endpoint mismatch at $a$ is at most $W(a)$. After reversing vertical coordinates if needed, the inner graph is concave and lies above its own chord. The outer graph exceeds its chord at $x$ by at most $D(x+w)(a-x)/(a+w)$, since the average slopes on the intervals to either side of $x$ differ by at most $D$. Hence on $[-w,0]$ the gap is at most

$$
\frac{x+w}{a+w}\bigl(W(a)+D(a-x)\bigr).
$$

Multiplying by $-x$ and integrating bounds its negative first moment by

$$
\frac{w^3}{6(a+w)}\bigl(W(a)+D(a+w/2)\bigr)
\le \frac{w^2 W(a)+Dw^3}{6}
\le \frac{a\delta W(a)}3.
$$

Adding the other gaps still gives less than $a\delta W(a)/2$. This again contradicts zero first moment. Consequently $L+2\delta\le2L$ in every direction. Integrating the directional inequalities proves the Euclidean arclength inequality, since the angular mean of the absolute projection of a tangent vector is a fixed multiple of its Euclidean length.

The argument uses convexity of the union to ensure overlapping fibers and to identify each outer graph with a concave boundary of the same centrally symmetric body. Bodies whose union with their reflection is nonconvex require a different justification at those steps.
