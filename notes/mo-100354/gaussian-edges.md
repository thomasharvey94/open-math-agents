# Spectral edges of a Gaussian symmetrized product

In [aslan's question](https://mathoverflow.net/questions/100354), fix a deterministic $N\times N$ sign matrix $X$, $N\ge1$. Let the entries of $W$ be independent standard real normals and set $A=X^TW+W^TX$. If $X$ is random and independent of $W$, the finite-sample formulas below apply conditionally on $X$.

**Finite-dimensional support.** There is no finite almost-sure upper bound on the largest eigenvalue or lower bound on the smallest. For every $i$, $A_{ii}=2\sum_r X_{ri}W_{ri}\sim N(0,4N)$, and the variational principle sandwiches it between the extreme eigenvalues. Consequently both tail events have positive probability beyond any finite threshold. The signs affect the sizes of typical extremes.

**Exact finite-dimensional law.** Write $G=X^TX$. Direct expansion and $\mathbb E[W_{ri}W_{sj}]=\delta_{rs}\delta_{ij}$ give

$$
\operatorname{Cov}(A_{ij},A_{kl})=
\delta_{jl}G_{ik}+\delta_{jk}G_{il}+\delta_{il}G_{jk}+\delta_{ik}G_{jl}.
$$

These entries are jointly centered Gaussian. Diagonal entries have variance $4N$, and off-diagonal entries have variance $2N$. The covariance formula also records the dependencies omitted by the marginal variances. For actual spectral quantiles, write $X=UDV^T$ with $D=\operatorname{diag}(s_i)$. The Gaussian density of $W$ is invariant under $W\mapsto U^TWV$, an orthogonal change of $N^2$ real coordinates. Therefore the spectrum has exactly the law of the spectrum of a symmetric matrix with **independent upper-triangular entries** having laws

$$
B_{ii}\sim N(0,4s_i^2),\qquad B_{ij}\sim N(0,s_i^2+s_j^2)\quad(i<j).
$$

Indeed, $V^TAV=DZ+Z^TD$, where $Z=U^TWV$ again has independent standard normal entries. Each unordered pair uses a disjoint set of coordinates of $Z$. This provides a finite simulation procedure for a specified $X$, including rank-deficient designs.

**A dimension-dependent bound valid for every design.** For every $0<\delta<1$, with probability at least $1-\delta$,

$$
\max\{|\lambda_{\min}(A)|,|\lambda_{\max}(A)|\}
\le 4\|X\|_{\rm op}\sqrt{2\{N\log 9+\log(2/\delta)\}} .
$$

For a deterministic unit vector $u$, $u^TAu=2(Xu)^TWu\sim N(0,4\|Xu\|_2^2)$, since $Wu\sim N(0,I)$. A maximal $1/4$-separated set on the unit sphere has at most $9^N$ points by comparing the volumes of disjoint radius-$1/8$ balls and a radius-$9/8$ ball. It covers the sphere. For symmetric $A$, approximating a unit extremizer $u$ by a net point $v$ gives $|u^TAu-v^TAv|\le2\|A\|_{\rm op}\|u-v\|\le\|A\|_{\rm op}/2$. Apply the Gaussian tail bound and a union bound over the net. Since $\|X\|_{\rm op}\le\|X\|_F=N$, this also gives a uniform order-$N^{3/2}$ bound for fixed confidence.

**Two incompatible edge scales on the same dimensions.**

* For $X=\mathbf1\mathbf1^T$, write $z=W^T\mathbf1=\sqrt N g$, where $g$ has independent standard normal entries. Then $A=\mathbf1z^T+z\mathbf1^T$. For $N\ge2$ its extreme eigenvalues are $\lambda_\pm=\mathbf1^Tz\pm\sqrt N\,\|z\|_2$, with $N-2$ other eigenvalues zero, counting multiplicity. For linearly independent vectors $u,z$, the matrix of $uz^T+zu^T$ in the basis $u,z$ of their span is $\begin{pmatrix}u^Tz&\|z\|^2\\\|u\|^2&u^Tz\end{pmatrix}$. The collinear case follows directly from rank one, including $z=0$. Cauchy–Schwarz gives the signs of the two roots. Thus $\lambda_\pm/N^{3/2}=\bar g\pm\sqrt{\overline{g^2}}\to\pm1$ in probability. In fact the probability of either normalized edge differing from its limit by more than $\epsilon>0$ is at most $\min(1,12/(N\epsilon^2))$. Apply Chebyshev to $\bar g$ and $\overline{g^2}$ at tolerance $\epsilon/2$, using variances $1/N,2/N$ and $|\sqrt y-1|\le|y-1|$ for $y\ge0$.
* For a Sylvester–Hadamard sign matrix of size $N=2^k$, $X^TX=NI$. Such matrices arise recursively from $H_1=(1)$ and $H_{2n}=\left(\begin{smallmatrix}H_n&H_n\\H_n&-H_n\end{smallmatrix}\right)$. All $s_i=\sqrt N$. Hence $A/\sqrt{2N}$ has exactly the real Gaussian orthogonal ensemble law with off-diagonal variance $1$ and diagonal variance $2$. The classical [Bai–Yin Wigner edge theorem](https://www.math.uci.edu/~rvershyn/teaching/2022-2023/bai-yin.pdf) gives $\lambda_{\max}(A)/N\to 2\sqrt2$ and $\lambda_{\min}(A)/N\to-2\sqrt2$ in probability. The lower edge follows by symmetry. The exact Gaussian matrix law and the net bound already distinguish this sequence from the preceding one without the edge theorem.

Both examples may be taken along the same powers of two. Their entries have identical marginal laws at each size. The singular values of the design determine which joint spectral law applies.

The accompanying Lean pair checks the covariance and marginal laws for the actual matrix product and strictly positive upper and lower Rayleigh-tail probabilities. The standalone supplements check the all-ones characteristic polynomial, its complete real root set, and joint independence of the upper triangle for orthogonal design columns. The confidence estimates and asymptotic limits are derived above.
