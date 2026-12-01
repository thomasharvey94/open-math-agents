# A bound when the two reflected boundaries share little area

Let $K$ be a convex body in $\mathbb R^d$, $d\ge2$, with centroid at the origin. Write $S$ for surface area, $C=K\cap(-K)$, and $Z=S_{d-1}(\partial K\cap\partial(-K))$, where $S_{d-1}$ denotes Hausdorff measure. Put $q=(2/(d+1))^{d-1}$. If $Z=0$, the ratio in Roland Bacher's question satisfies

$$\rho(K)\le 2/q-1.$$

In the plane this gives the sharp value $2$ among bodies with zero shared boundary length. Every triangle attains it. The thin prisms giving unbounded ratios in dimensions three and higher have common boundary facets. [Original problem](https://mathoverflow.net/questions/60191) · [Prism and simplex computations](prism-simplex.md)

**Proof.** The classical centroid inclusion gives $-K/d\subseteq K$. For $x,y\in K$, the point $(x-y)/(d+1)$ is a convex combination of $x$ and $-y/d$ with respective coefficients $1/(d+1)$ and $d/(d+1)$. Interchanging $x,y$ shows that it also belongs to $-K$. Hence $(K-K)/(d+1)\subseteq C$. [Centroid inclusion, Chapter 2](https://www.renyi.hu/~carlos/Book-Brunn-Minkowski.pdf)

For an orthogonal projection $P$ onto a hyperplane, Brunn–Minkowski in dimension $d-1$ yields $|P(K-K)|\ge2^{d-1}|P K|$. Therefore $|P C|\ge q|P K|$ in every direction. Integrating over directions and using Cauchy's surface area formula gives $S(C)\ge q S(K)$. In the planar case this step only needs the width identity $|P(K-K)|=2|PK|$ and the perimeter formula. [Cauchy's formula](https://arxiv.org/abs/1604.05815)

Each boundary point of $C$ is in exactly one of three disjoint sets: the shared boundary, the part of $\partial K$ strictly inside $-K$, or its reflection. Thus $S(C)=Z+2A_-$, while $S(K)=Z+A_-+A_+$. With $Z=0$ this gives $\rho=2S(K)/S(C)-1$, proving the claim. On each side of a triangle the middle third reflects inside and the other two thirds reflect outside.

More generally write $z=Z/S(K)$. If $z<q$, the same two identities give

$$\rho(K)\le\frac{2-q-z}{q-z}.$$

Consequently, a sequence with $\rho\to\infty$ in fixed dimension must have $\liminf Z/S(K)\ge q$. The maximum in the plane for bodies with positive shared boundary length is not decided by this estimate.

