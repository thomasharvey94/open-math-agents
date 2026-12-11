# How accurately do two triangles represent a toric Bézier square?

A CAD engineer can certify the deviation before replacing a four-corner rational patch by two triangles. For a 100 mm square with one corner raised 2.4 mm, weighting its two diagonal corners by 23 and the other corners by 1 guarantees **at most 50 μm** of displacement anywhere on the panel when positions are compared at the same physical horizontal coordinates. The centre attains the bound. Weight 22 misses the tolerance at 52.174 μm.

![Height error over the CAD panel and maximum error as the corner weight varies](patch-clearance.svg)

## What the general gluing results establish

The source asks how toric Bézier patches for a subdivision of a lattice polytope fit together and relate to the global patch. Specify the underlying finite point set $A$ first. The nonnegative toric model lives in the simplex of normalized coefficients indexed by $A$. A cell of a subdivision has its own point configuration $F\subset A$, whose model embeds in that simplex by setting coefficients outside $F$ to zero. For a face-to-face subdivision with compatible face data, two incident cell models share the model of their common face. Assign the same weights up to a common torus rescaling and the same control points on that face. The resulting geometric boundary agrees. One can choose matching face parameters using the inverse of the moment projection on the face. A control-point projection can additionally identify unrelated parts of the surface. Introducing a new vertex outside $A$ changes the point configuration and requires new patch data. [Original question](https://mathoverflow.net/questions/386774) · [García-Puente and Sottile on parametrizations](https://arxiv.org/abs/0706.2116)

A subdivision is regular when a height assigned to each point of $A$ induces its cells as projected upper faces. If $\lambda_a$ are those heights, varying positive weights as $w_a s^{\lambda_a}$, $s\to\infty$, makes the global toric model converge in Hausdorff distance to the union of the corresponding weighted cell models. García-Puente, Sottile and Zhu give the surface-patch result. Postinghel, Sottile and Villamizar treat arbitrary finite real point configurations in any dimension and characterize subsequential limits of all positive torus translates. The necessity of regularity is a statement about the lifted coefficient-space complex. A noninjective projection to CAD control space can hide distinctions between configurations. An arbitrary compatible subdivision can define a piecewise patch in its own right. A global weight degeneration requires a regular subdivision of the original configuration. [García-Puente, Sottile and Zhu](https://arxiv.org/abs/1006.4903) · [Postinghel, Sottile and Villamizar, Theorems 3.2 and 3.3](https://arxiv.org/abs/1312.3834)

The published results answer the literature question and describe limiting sets. The finite calculation below gives an exact error and a weight-selection rule for the four-corner square. It covers positional continuity and error. Tangent-plane continuity across general toric seams requires further conditions. [Research on tangent-plane continuity](https://www.sciencedirect.com/science/article/pii/S0167839615000400)

## Exact error at finite weights

Take the unit-square corners in the order $00,10,01,11$. Their control points $P_{00},P_{10},P_{01},P_{11}$ may lie in any real normed vector space. With arbitrary strictly positive corner weights, define

$$
t=\sqrt{\frac{w_{00}w_{11}}{w_{10}w_{01}}},\qquad
K=P_{00}-P_{10}-P_{01}+P_{11}.
$$

The patch combines the controls with normalized coefficients $(a,b,c,d)$. In the positive monomial chart these are proportional to

$$(w_{00},\ w_{10}q,\ w_{01}r,\ w_{11}qr),\qquad q,r>0.$$

Consequently $ad=t^2bc$. Use the same moment position $(x,y)=(b+d,c+d)$ on the patch and on the two triangles along the $00$–$11$ diagonal. This choice gives a canonical correspondence including the edges. To see how to reconstruct the coefficients from a position, let $z=d$. On the interval $[\max(0,x+y-1),\min(x,y)]$ solve

$$(1-x-y+z)z=t^2(x-z)(y-z).$$

The left side increases and the right side decreases, with opposite weak inequalities at the two endpoints. A nondegenerate interval has exactly one solution, and a degenerate interval already specifies $z$. The resulting coefficients are $(1-x-y+z,x-z,y-z,z)$.

Write $m=\min(b,c)$. The barycentric coefficients of the triangulated surface at the same moment position are $(a+m,b-m,c-m,d+m)$. The coefficients are nonnegative, sum to one, preserve the two moments, and have either $b-m=0$ or $c-m=0$, selecting the correct triangle. Thus the displacement is exactly $-mK$. Since $2tm\le 2t\sqrt{bc}=2\sqrt{ad}\le a+d$ and $2m\le b+c$, one obtains $m\le1/[2(1+t)]$.

Equality is attained at the moment centre. Take $q=w_{00}/(tw_{10})$ and $r=w_{00}/(tw_{01})$, which yield $(a,b,c,d)=(t,1,1,t)/[2(1+t)]$. The result is therefore sharp for every positive set of weights.

$$
\max_{(x,y)\in[0,1]^2}
\|P_{\rm smooth}(x,y)-P_{\rm triangles}(x,y)\|
=\frac{\|K\|}{2(1+t)}.
$$

For tolerance $\varepsilon>0$, the $00$–$11$ split meets the requirement exactly when $t\ge \|K\|/(2\varepsilon)-1$. When the split is selectable, the other diagonal has the same formula with $1/t$ in place of $t$, by reversing one square coordinate. Choose the diagonal whose endpoint weights have the larger product. Either split is exact when $K=0$.

This maximum also bounds the ordinary Hausdorff distance of the two image sets because every point has its paired point on the other image. The two error metrics can differ. For scalar controls $(0,0,0,1)$ the two image sets both equal the interval $[0,1]$, while their moment-matched maximum error is positive. Raw rational parameters also differ from moment coordinates. For the symmetric weight family $(t,1,1,t)$, every fixed $q,r>0$ converges to the diagonal face as $t\to\infty$. Recovering the rest of the limiting triangles involves parameter values varying with $t$.

## Verification

The Lean theorem `sharp_patch_error` verifies the maximum and its attainment for arbitrary strictly positive weights and controls in any real normed vector space. Its coefficient bound also covers nonnegative boundary coefficients. The formal proof models the canonical $00$–$11$ piecewise affine interpolant by its exact weights. The general subdivision results above are credited to their original authors. [Lean proof](Accuracy.lean) · [Pinned Lean 4.33.1 check](check.sh)

Run `python replay.py` for an independent exact-rational replay. It checks 12,117 patch evaluations on two control nets using 21 choices of positive weights, with $t$ values below, at and above 1. The independent triangle evaluator uses the two explicit triangle formulas in moment coordinates. The replay checks four edge cases, attains the maximum in every weight gauge, and verifies the 22-versus-23 CAD decision. Run `python replay.py --figure` with NumPy and Matplotlib to regenerate the figure. [Replay and figure source](replay.py)
