# Projected variation and Euclidean arc length

Let \(\gamma:[a,b]\to\mathbb R^2\) be continuous, injective and of bounded variation. For \(0\leq\theta\leq\pi\), let \(p_\theta(x,y)=x\cos\theta+y\sin\theta\). The theorem Bacher.PlanarCrofton.arc_crofton in the accompanying Lean file proves

\[
2\mathcal H^1(\gamma([a,b]))
=\int_0^\pi \operatorname{Var}_{[a,b]}(p_\theta\circ\gamma)\,d\theta .
\]

The proof first identifies metric variation with Hausdorff length. For the lower bound, the distance to the first endpoint maps a connected subarc onto a set containing the interval between zero and its chord length. The distance map is 1-Lipschitz. Consecutive subarcs of an injective curve intersect only at their joining endpoint, so summing gives the inscribed polygonal length bound. For the upper bound, the natural arclength parametrization is 1-Lipschitz on a subset of the interval from zero to the total variation.

The angular identity holds for arbitrary maps and parameter sets when both sides are interpreted as extended nonnegative variations. On a finite set of ordered parameters it follows by inserting the largest parameter and integrating the projected chord length. For an arbitrary set take the supremum over its finite subsets. The strict subgraphs of the continuous finite-partition variations form an open cover of their union in angle-times-height space. Second countability extracts a countable subfamily with the same supremum. Its finite unions are directed by inclusion, so monotone integration gives the identity.

For Bacher’s reflection ratio, the next step for unrestricted convex bodies is to identify the angular variations of the marked parts of the boundary with their actual line-crossing counts. The separate polygon proof performs that identification for arbitrary marked subsets of finitely many straight edges.
