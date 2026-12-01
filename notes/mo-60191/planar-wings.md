# Centered heptagons with planar reflection ratio approaching three

Roland Bacher asks for the maximum of the ratio of the length of the outer boundary pieces of a centered convex body to the length of its inner boundary pieces under reflection about its centroid. Boundary pieces shared with the reflection contribute to neither length. In the plane the supremum is at least **3**, already for heptagons symmetric about a line. One explicit example has ratio $(8\sqrt{577}+75)/124>2$. [Original question](https://mathoverflow.net/questions/60191/maximum-of-a-function-on-d-dimensional-convex-compact-sets)

## Construction and centroid

Take $0<h<k$, $w>0$, and set
$$
H=\frac{4(k-h)}{3(k+h)^2 h w^2}+\frac{2hw}{3},\qquad
M=\frac{H-1}{h},\qquad U=\frac2{k+h},\qquad b=M+U.
$$
Choose the parameters so that $M>w$. For $0\le s\le b$ put
$$
f(s)=\min(H-hw,H-hs),\qquad
g(s)=\min(H-hs,1-k(s-M)).
$$
Our polygon has vertical slices $-g(|x|)\le y\le f(|x|)$, for $|x|\le b$. Both upper functions $f(|x|)$ and $g(|x|)$ are concave. The slice lengths are positive for $|x|<b$ and vanish at $|x|=b$. In cyclic order its seven vertices are
$$
(-b,1-hU),\quad(-M,-1),\quad(0,-H),\quad(M,-1),\quad
(b,1-hU),\quad(w,H-hw),\quad(-w,H-hw).
$$
We will stretch the polygon by $(x,y)\mapsto(\lambda x,y)$ with $\lambda>0$.

The horizontal first moment vanishes by symmetry. The vertical first moment before stretching is $\int_0^b(f^2-g^2)\,ds$. On $0<s<w$ it equals minus the moment of the removed triangular cap of area $hw^2$ and centroid height $H-2hw/3$. On $w<s<M$ the integrand vanishes. On the two outer wings the contribution is
$$
\int_0^U\big((1-hu)^2-(1-ku)^2\big)\,du
=\frac{4(k-h)}{3(k+h)^2}.
$$
The definition of $H$ makes the total zero. Stretching preserves this centroid.

## Reflected boundary lengths

Write $u_0=1/k$, $\delta=U-u_0>0$, $A=\sqrt{\lambda^2+h^2}$ and $B=\sqrt{\lambda^2+k^2}$. Reflection changes the slice $[-g,f]$ to $[-f,g]$ at the opposite horizontal coordinate. The table gives the classification on the positive half of the polygon. Endpoints have zero length.

| Original horizontal coordinate | Upper boundary | Lower boundary |
| --- | --- | --- |
| $0<s<w$ | interior | exterior |
| $w<s<M$ | common | common |
| $M<s<M+u_0$ | exterior | interior |
| $M+u_0<s<b$ | exterior | exterior |

Accounting for both halves gives
$$
L_+=2(w+U)A+2\delta B,\qquad
L_-=2w\lambda+2u_0B,\qquad
L_0=4(M-w)A.
$$
For $h=1,\ k=7,\ w=1/28,\ \lambda=24$ these give $A=\sqrt{577}$, $B=25$ and
$$
\rho=\frac{8\sqrt{577}+75}{124}>\frac{267}{124}>2.
$$

For integers $N\ge3$ take $h=1,\ k=N,\ w=N^{-2},\ \lambda=N^2$. Here $M>w$ since $4(N-1)N^4/(3(N+1)^2)\ge (N-1)N^2/3\ge6$. Upon dividing numerator and denominator of $\rho$ by $2u_0B$, we have $w/u_0\to0$, $U/u_0\to2$, $\delta/u_0\to1$, $A/B\to1$ and $\lambda/B\to1$. Thus $\rho\to3$.

## Optimization within the construction

The same family has supremum exactly $3$ even allowing arbitrary invertible linear changes. Project edge displacements by $(x,y)\mapsto\alpha x+\beta y$. For $\beta\ne0$ let $q=|\alpha/\beta|$. The contributions of mirror-related displacements of slopes $h$ and $-h$ add to $2|\beta|\max(q,h)$ per unit horizontal extent, and likewise for $k$. The directional ratio is therefore
$$
R(q)=\frac{(w+U)\max(q,h)+\delta\max(q,k)}
{wq+u_0\max(q,k)}.
$$
It decreases for $0\le q\le h$, increases for $h\le q\le k$ because $(w+U)u_0>w\delta$, and is constant for $q\ge k$. Its maximum is the larger of
$$
R(0)=1+hw,\qquad R(k)=1+\frac{2\delta}{w+u_0}<3.
$$
The horizontal direction $\beta=0$ gives the latter value too. With $z=hw$ and $r=k/h$, the assumption $M>w$ gives $z^2(3+z)<4(r-1)/(r+1)^2\le1/2$, the last inequality following from $(r-3)^2\ge0$. Hence $R(0)<2$. For any fixed linear change the ordinary length of a transformed edge is a common positive multiple of the angular integral of the absolute value of its projections, so the directional bound implies the ordinary ratio is strictly below $3$.

The construction establishes a lower bound for the unrestricted planar problem. An independent exact-arithmetic check in the accompanying file clips the reflected polygon edges against the original seven half-planes and verifies the centroid using the signed-area formula.
