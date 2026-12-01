# The sharp planar supremum is three

For a planar compact convex body $K$ with interior and centroid zero, the boundary length whose reflection lies outside $K$ is strictly less than three times the length whose reflection lies in the interior of $K$, provided $K\ne-K$. The heptagons in the accompanying note approach three. Thus the planar supremum in [Bacher's question](https://mathoverflow.net/questions/60191/maximum-of-a-function-on-d-dimensional-convex-compact-sets) is three and there is no maximum.

## Projected boundary lengths

Fix a horizontal coordinate $x$ and integrate $|dx|$ along the exterior-reflected and interior-reflected parts of the boundary, giving $E,I$. Write $[-c,c]$ for the projection of $K\cap(-K)$, and $[-c-q,c+p]$ for that of $K$. Reverse $x$ if needed so $p\ge q\ge0$. The origin is interior to $K$, hence $c>0$.

We recall an elementary consequence of the centroid condition. In any direction, use a coordinate $t$ measured from one supporting line, so that the projection spans $[0,d]$. The slice width $w(t)$ is nonnegative and concave. Concavity and $w(d)\ge0$ imply $w(t)/(d-t)$ is nondecreasing for $0\le t<d$. Put $m=d/3$ and $k=w(m)/(d-m)$. Then $(t-m)[w(t)-k(d-t)]\ge0$ and $\int_0^d(t-m)(d-t)\,dt=0$, giving $\int_0^d(t-m)w(t)\,dt\ge0$. Applying the same argument from the other end places the centroid in $[d/3,2d/3]$. In every direction, each support distance from the centroid is therefore at most twice the opposite one, which implies $-K/2\subseteq K$ by the supporting half-plane characterization of a convex body. For $a,b\in K$, both $(a-b)/3=a/3+(2/3)(-b/2)$ and its negative now belong to $K$. Thus $(K-K)/3\subseteq K\cap(-K)$, and projection gives $c\ge p+q$.

Let $F$ and $G$ be the concave upper roofs of $K$ and $-K$. The vertical fiber of $K$ at $x$ is $[-G(-x),F(x)]$. On $(-c,c)$ the two fibers overlap with positive length, since the core has interior. Each unequal upper pair $F(x),G(x)$ contributes one interior-reflected and one exterior-reflected boundary endpoint between abscissae $x$ and $-x$. Equal endpoints contribute neither. Outside the core projection the whole fiber boundary is exterior-reflected. Vertical faces have zero projected length. Consequently, for $H=F-G$,
$$
 I=|\{x\in[-c,c]:H(x)\ne0\}|,\qquad E=I+2(p+q).
$$
We prove $I\ge p+q$, with strict inequality whenever $p>q$. The case $p=q=0$ is immediate. Consider the remaining case under the hypothesis $I\le p+q\le c$ and $p>0$. Integrating the slice widths, the contribution of $[-c,c]$ to the horizontal first moment is $\int_{-c}^c xH(x)\,dx$.

## Slopes and moments

Write $v=F(c)+G(-c)>0$. The right wing width $W_R(z)=F(c+z)+G(-c-z)$ satisfies $W_R(z)\ge v(1-z/p)$ on $[0,p]$ by concavity. For any $-c\le x<y\le c$, ordered secant slopes give
$$
 \frac{G(y)-G(x)-F(y)+F(x)}{y-x}
 \le\frac{G(-c)-G(-c-p)-F(c+p)+F(c)}p
 =\frac{v-W_R(p)}p\le\frac vp.
$$
Thus $H(y)\ge H(x)-(v/p)(y-x)$. A positive component of $H$ meeting $x<0$ closes at a zero of $H$ at its right endpoint $b<c$, since a component meeting $x<0$ and extending to $c$ has length strictly greater than $c\ge I$. On this component $H(x)\le(v/p)(b-x)$. Likewise on a negative component meeting $x>0$, its left endpoint $a>-c$ is a zero and $-H(x)\le(v/p)(x-a)$. A component of length $\ell$ therefore contributes at most $(v/p)c\ell^2/2$ to the absolute value of the negative horizontal moment.

If $q=0$, all negative moment is central, so is at most $(v/p)c I^2/2$. The right wing supplies positive moment at least $vp(c+p/3)/2$. The zero centroid forces $I^2\ge p^2(1+p/(3c))>p^2$, contradicting our assumption. This includes a shorter support whose point lies inside the opposite fiber.

Suppose $q>0$. The fibers at $c$ touch at one point, because otherwise continuity at this interior coordinate of both projection domains would extend the core to the right. The touch at $-c$ is the reflected point. A vertical shear makes both heights zero and leaves $x$, the projected lengths, and the horizontal first moment unchanged. Reversing $y$ if necessary arranges that the lower roof of $K$ touches the upper roof $G$ of $-K$ there. Reflection gives the same ordering at both ends. In particular $G(\pm c)=0$ and $F(\pm c)>0$.

Choose horizontal and vertical units so $p=1$ and $F(c)=v=1$. Set $r=q/p$ in these normalized coordinates and $\tau=F(-c)>0$. The earlier slope estimate and its counterpart from the left wing now read
$$
 -(y-x)\ \le\ H(y)-H(x)\ \le\ (\tau/r)(y-x)\qquad(-c\le x<y\le c).
$$
For the upper estimate, bound the secant of $F$ above by that on $[-c-r,-c]$ and the secant of $G$ below by that on $[c,c+r]$. Their difference is at most the left wing's initial width $\tau$ divided by $r$, since its terminal width is nonnegative.

The equality set $H=0$ has positive length. Let $s<t$ be its first and last points and put $\alpha=s+c$, $\beta=c-t$. Since $H(-c)=\tau$ and $H(c)=1$, the slope estimates give
$$
 \alpha\ge\tau,\qquad \beta\ge r/\tau,\qquad
 \tau+r/\tau\le I\le1+r.
$$
Hence $r\le\tau\le1$. If $r=1$ these bounds force $\tau=1$ and $I=2=1+r$, as required. Assume $r<1$. Put $T=1+r-\beta$, so $\tau\le T\le c$ and $I-\beta\le T$. Also $c\ge1+r$.

## Positive and negative contributions

The right wing contributes positive horizontal moment at least $c/2+1/6$, by integrating $(c+z)(1-z)$ on $[0,1]$. The rightmost central component $(t,c)$ is positive and lies to the right of zero. With $\gamma=r/\tau\le\beta$ the bound $H(c-z)\ge1-z/\gamma$ gives another positive contribution at least
$$
 \int_0^\gamma(c-z)(1-z/\gamma)\,dz=c\gamma/2-\gamma^2/6 .
$$

To bound the left wing, use the common roof value $F(t)=G(t)$. The secant slope of $F$ on $[-c-z,-c]$ is at least its slope on $[t,c]$, while the slope of $G$ on $[c,c+z]$ is at most its slope on $[t,c]$. Subtracting the former and adding the latter, using $F(c)-G(c)=1$ and $\beta=c-t$, gives for $0\le z\le r$
$$
 W_L(z)=F(-c-z)+G(c+z)\le\tau-z/\beta .
$$
The absolute value of the left wing's negative moment is therefore at most
$$
 \tau(cr+r^2/2)-(cr^2/2+r^3/3)/\beta .
$$

For the remaining negative contributions we retain the horizontal weight in the earlier component estimate. On a positive component $(a,b)$ meeting $x<0$, we have $H(x)\le b-x$ and $\max(-x,0)\le c-(x-a)$, since $a\ge-c$ and $b-a\le c$. For a negative component meeting $x>0$ use the reflected bounds. Thus a component of length $\ell$ contributes at most
$$
 \Phi(\ell)=\int_0^\ell(c-z)(\ell-z)\,dz
 =c\ell^2/2-\ell^3/6 .
$$
On $[0,c]$ this function is increasing and superadditive, since $\Phi(a+b)-\Phi(a)-\Phi(b)=ab(c-(a+b)/2)$. The components contributing negative moment together have lengths totaling at most $I-\beta\le T$. Therefore all negative central moment has absolute value at most $\Phi(T)$.

## Algebraic comparison

Combining the preceding integral estimates, six times the horizontal first moment of $K$ is at least
$$
 J=3c\left[1+r/\tau-T^2-2\tau r+r^2/\beta\right]
    +1-(r/\tau)^2-3\tau r^2+2r^3/\beta+T^3 .
$$
We show $J>0$. View it as a function of $\beta$ on $[r/\tau,1+r-\tau]$ with $T=1+r-\beta$. Its derivative divided by three is
$$
 2cT-T^2-(c+2r/3)(r/\beta)^2.
$$
Since $\tau\le T\le c$, $r/\beta\le\tau\le1$ and $c\ge1+r$, this is at least
$$
 2c\tau-(1+c+2r/3)\tau^2
 \ \ge\ \tau(c-1-2r/3)\ \ge0.
$$
It suffices to take $\beta=\gamma=r/\tau$. At this endpoint put $T_0=1+r-\gamma$. We have $\tau\le T_0\le1$, since $T_0-\tau=(1-\gamma)(1-\tau)\ge0$ and $r\le\gamma$. The bracket multiplying $3c$ reduces to $1-T_0^2+\gamma-\tau r\ge0$. The remaining terms reduce to $1-\gamma^2-\tau r^2+T_0^3\ge0$, using $\gamma\le1$ and $T_0^3\ge\tau^3\ge\tau r^2$. If $\tau<1$ then $\gamma-\tau r>0$. If $\tau=1$, then $\gamma=r<1$, so $1-\gamma^2>0$. In both cases the horizontal first moment is positive, contradicting the centroid.

This proves $E\le3I$ in every direction and $E<3I$ whenever the two support distances differ. For $K\ne-K$, its support function differs from that of $-K$ in some direction, since the support function determines a compact convex set. By continuity the two supports differ on a nonempty open arc of directions. Averaging gives a strict inequality for Euclidean boundary arclength, because the angular average of the absolute projection of a unit tangent vector is constant. In particular the denominator is positive for every nonsymmetric $K$. Symmetric bodies have ratio $1$ by the original convention. The explicit heptagons approaching $3$ show that this strict upper bound is the supremum.
