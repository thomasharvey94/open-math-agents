# Counting endpoints on a curved boundary patch

Let \(K\) be a compact convex body with interior in the Euclidean plane. Suppose that \(h:[a,b]\to\mathbb R\) is continuous and concave and that its graph \(\Gamma\) lies in \(\partial K\). For a line \(p_\theta(z)=t\), where \(p_\theta(x,y)=x\cos\theta+y\sin\theta\), count the endpoints of its chord in \(K\) that belong to \(\Gamma\). Let \(S_\Gamma(\theta)\) be the integral of this count over offsets \(t\), with count zero for lines missing \(K\). The theorem Bacher.PlanarCrofton.curved_patch proves

\[
\int_0^\pi S_\Gamma(\theta)\,d\theta=2\mathcal H^1(\Gamma).
\]

For \(0\le\theta\le\pi\), the height \(x\mapsto x\cos\theta+h(x)\sin\theta\) is concave. Split its domain at a maximizer. Each arm is monotone and each projected value below the maximum has at most one preimage per arm. A boundary point over an interior offset is a chord endpoint. Apart from the two supporting offsets and the maximum, integration therefore counts each arm's projected width once. Their sum is precisely the projected total variation. A possibly flat interval of maximizers affects just one offset. The angular integration then follows from the checked arc-length formula.

The proof allows flat pieces, corners, and intervals reduced to a point. It applies directly to every closed subinterval of an upper boundary graph. Extending to the portions of an arbitrary convex boundary selected by the source's inside and outside conditions requires a countable aggregation of such patches, as well as the lower graph and the vertical supporting segments. The separate polygon theorem already gives the strict ratio for every compact nonsymmetric convex polygon with interior and centroid at the origin.
