# Exact eccentricity of a centered Gaussian sample

Take $T\ge 3$ independent recordings of two independent standard normal channels. Write $A$ and $D$ for their centered sums of squares, $B$ for their centered cross sum, and $H=\left(\begin{smallmatrix}A&B\\ B&D\end{smallmatrix}\right)$. The standardized determinant

$$W=\frac{4(AD-B^2)}{(A+D)^2}$$

has the beta distribution with parameters $((T-2)/2,1)$. Thus the eccentricity $e=(\lambda_{\max}-\lambda_{\min})/(\lambda_{\max}+\lambda_{\min})$ satisfies $\Pr(e\ge q)=(1-q^2)^{(T-2)/2}$ for $0\le q\le1$. This route works for three recordings, where the usual Wishart density has a singularity at the boundary.

## The rotation argument

Combine each pair of readings into a complex number $z_k$. Center these numbers and form

$$V=\frac{\sum_k(z_k-\bar z)^2}{\sum_k |z_k-\bar z|^2}
=\frac{A-D+2iB}{A+D}.$$

The trace $A+D$ is positive almost surely because two independent continuous readings in one channel almost surely differ. Direct expansion gives $W=1-|V|^2$. Rotating all recordings by a unit complex number $u$ preserves their joint Gaussian law and sends $V$ to $u^2V$. Every rotation has a square root, so the law of $V$ is invariant under every planar rotation. Two finite rotation-invariant measures on the plane with the same real-coordinate marginal agree. Indeed, rotate the direction in each characteristic function onto the real axis.

## The one-dimensional comparison

Set $b=(T-1)/2$ and $a=b-1/2$. Rotating the constant vector in recording space onto a coordinate axis shows that centering removes precisely one Gaussian coordinate from each column. Consequently $A/2$ and $D/2$ are independent gamma variables with shape $b$ and rate one. One proof of this gamma law factors the Laplace transform over the independent coordinates. For $s\ge0$ the resulting transform is $(1+s)^{-b}$, equal to the gamma transform. The values at nonnegative integer $s$ already determine the distribution because the transform values are the moments of the bounded variable $\exp(-A/2)$.

The ratio of independent gamma variables of shapes $b,b$ and a common rate, divided as $A/(A+D)$, has distribution $\operatorname{Beta}(b,b)$. Thus $\operatorname{Re} V$ has the law of $U=2Y-1$ for $Y\sim\operatorname{Beta}(b,b)$. To identify the circular law, sample $W_0\sim\operatorname{Beta}(a,1)$ and independently sample a uniformly distributed unit complex number $L$. The candidate is $V_0=\sqrt{1-W_0}\,L$.

Both real coordinates are bounded by one, so it suffices to compare all moments. Integration by parts against the symmetric beta density gives

$$ (2b+k+1)\,\mathbb E[U^{k+2}]=(k+1)\,\mathbb E[U^k],
\qquad \mathbb E U=0. $$

For $k=2j$, the consecutive even-moment ratios for $\sqrt{1-W_0}$ and $\operatorname{Re}L$ are $(j+1)/(a+j+1)$ and $(2j+1)/(2j+2)$, respectively. Their product gives $(k+1)/(2b+k+1)$. The odd angular moments vanish. Hence all moments match, and the two circular laws agree by the rotation argument. Since $1-|V_0|^2=W_0$ almost surely, this identifies the law of the actual sample determinant.
