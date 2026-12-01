# When is the Fourier-masked covering bound sharp?

For fixed dimensions and fixed unit vectors $a,b$, the exponent $m+n-1$ is exact as $\epsilon\downarrow0$. The dependence on the dimensions at fixed resolution varies with the vectors. Coordinate vectors can require exponentially many balls in $m+n$, while flat vectors in the square case require only polynomially many balls at fixed $0<\epsilon\le1/4$. The vectors and coefficients in S.B.'s question are real, and distances between their complex matrix images use the Euclidean operator norm. The author's linked definition uses an unnormalized DFT with entry moduli one. [MathOverflow question by S.B., CC BY-SA 3.0](https://mathoverflow.net/questions/180190) · [Author's DFT convention](https://math.stackexchange.com/questions/854451/spectral-norm-of-a-hadamard-product)

## Fixed vectors and dimensions

Write $d=m+n-1$ and $\mathcal T=\{ax^\top+yb^\top\}$. The kernel of $(x,y)\mapsto ax^\top+yb^\top$ is the real line spanned by $(b,-a)$. To see this, select a nonzero coordinate of $a$. Its row determines every coordinate of $x$ as the same multiple of $b$, after which a nonzero coordinate of $b$ determines $y$. The map $X\mapsto F\odot X$ is injective and Frobenius-isometric on real matrices since each Fourier entry has modulus one. Its image of $\mathcal T$ is therefore a real $d$-dimensional space. The source set is its Frobenius unit ball.

For $0<\epsilon$, the internal covering number satisfies

$$\max\left\{1,\left(\frac{1}{\sqrt m\,\epsilon}\right)^d\right\}\le N(\epsilon)\le\left(1+\frac{2}{\epsilon}\right)^d.$$

Indeed $\|M\|_{\rm op}\le\|M\|_F\le\sqrt m\,\|M\|_{\rm op}$. The first inequality follows by applying Cauchy–Schwarz to each row. For the second, each row has Euclidean norm at most $\|M\|_{\rm op}$. Thus an operator ball of radius $1/\sqrt m$ inside the image space lies in the source set. Covering its volume by operator balls of radius $\epsilon$ gives the lower bound. For the upper bound take a maximal $\epsilon$-separated set within the source set. The half-radius balls about its points have disjoint interiors and lie in the operator ball of radius $1+\epsilon/2$. Comparing volumes gives the stated bound. In particular $\log N(\epsilon)/\log(1/\epsilon)\to d$.

The same lower bound applies when centers may be arbitrary complex matrices. Each ambient operator ball is contained in a Frobenius ball of radius $\sqrt m\,\epsilon$. Orthogonal projection for the real Frobenius inner product onto the $d$-dimensional image space does not enlarge the distance to any point in that space. The resulting Frobenius balls cover the unit ball there.

## Coordinate vectors give worst-case sharpness

Take $a=e_i$, $b=e_j$. The transformed matrices are supported on the union of row $i$ and column $j$. The squared Frobenius norm is at most the sum of the squared norms of that row and column, each at most $\|M\|_{\rm op}^2$. Thus

$$ N(\epsilon)\ge(1/(\sqrt2\,\epsilon))^d. $$

The estimate holds for ambient centers too. Restrict any matrix to that row and column, undo the unit-modulus phases and take real parts. This projection fixes the selected subspace, and its Euclidean output norm is at most $\sqrt2$ times the operator norm of the input. This gives the volume comparison for every center, including centers outside the image.

A quantitative version for arbitrary $a,b$ is

$$N(\epsilon)\ge\frac{\|a\|_\infty^{n-1}\|b\|_\infty^{m-1}}{(\sqrt2\,\epsilon)^d}.$$

Choose coordinates $i,j$ where $|a_i|=\|a\|_\infty$ and $|b_j|=\|b\|_\infty$. Parametrize the Frobenius unit ball by $X=au^\top+vb^\top$ with $v\perp a$. These coordinates are isometric because $\|X\|_F^2=\|u\|_2^2+\|v\|_2^2$. The row-and-column projection gives row $w=a_i u+v_i b$ and the column entries $a_{-i}u_j+b_jv_{-i}$. Subtracting $w_j a_{-i}/a_i$ from the latter makes the Jacobian block triangular. Its second block is $b_j$ times $v\mapsto v_{-i}-a_{-i}v_i/a_i$ on $a^\perp$. The inverse of this last map sends $z$ to the orthogonal projection of $(0,z)$ onto $a^\perp$, where the zero is inserted at $i$. Its absolute Jacobian is $|a_i|$. Indeed the Gram matrix of the restricted projection on $e_i^\perp$ is $I-a_{-i}a_{-i}^\top$, of determinant $1-\|a_{-i}\|^2=a_i^2$. Including the first block, the absolute Jacobian is $|a_i|^{n-1}|b_j|^{m-1}$. The projected unit ball is an ellipsoid with that fraction of the Euclidean unit-ball volume. Each covering operator ball projects into a Euclidean ball of radius $\sqrt2\,\epsilon$, giving the inequality.

## Flat square vectors give a different answer at coarser resolution

Take $m=n$ and $a=b=(1,\ldots,1)/\sqrt n$. Put $U=F/\sqrt n$, a unitary matrix. In the preceding orthogonal coordinates the image is

$$T(u,v)=U\operatorname{diag}(u)+\operatorname{diag}(v)U,\qquad \sum_i v_i=0,\quad \|u\|_2^2+\|v\|_2^2\le1.$$

Hence $\|T(u,v)\|_{\rm op}\le\|u\|_\infty+\|v\|_\infty$, while $\|T(u,0)\|_{\rm op}=\|u\|_\infty$. An external sup-norm $\epsilon/4$-net for the Euclidean unit ball in $2n$ coordinates yields an internal operator $\epsilon$-net: from each cell intersecting the admissible parameters choose one admissible representative. Conversely, each $2\epsilon$-separated family in the $u$-only Euclidean ball gives an operator-norm packing, hence a lower bound even on external covers. The standard entropy estimates for $\ell_2^n\hookrightarrow\ell_\infty^n$ now give, with absolute comparison constants,

$$\log N(\epsilon)\asymp\begin{cases} n\log(1+1/(\epsilon\sqrt n)), &0<\epsilon\le n^{-1/2},\\ \epsilon^{-2}\log(1+n\epsilon^2),& n^{-1/2}\le\epsilon\le 1/4.\end{cases}$$

Here both assertions are intended for $\epsilon\le1/4$; the first also describes the small-resolution limit for every fixed $n$. The classical comparison follows from Schütt's finite-dimensional entropy estimates and subsequent refinements. [Kossaczká and Vybíral, *Entropy numbers of finite-dimensional embeddings*, Theorem 2](https://arxiv.org/abs/1802.00572)

There is also a direct proof in the coarse regime. Round each of $2n$ coordinates toward zero in steps of $\epsilon/2$. Two points in one cell differ in operator norm by at most $\epsilon$. The integer labels $w_i$ satisfy $\sum |w_i|\le\sum w_i^2\le4/\epsilon^2$. Replacing positive and negative parts by separate nonnegative integer coordinates gives at most $\binom{4n+K}{K}$ labels, where $K=\lfloor4/\epsilon^2\rfloor$. For the lower bound take $k=\lfloor1/(8\epsilon^2)\rfloor$, choose any $k$ positions and fill them independently with $\pm1/\sqrt k$ in $u$, setting $v=0$. Distinct words have distance at least $1/\sqrt k>2\epsilon$, giving $2^k\binom nk$ necessary balls. In the stated range $1\le k\le n$ and these estimates give the claimed logarithmic order. This also explains why the ranks of the unmasked matrices alone cannot determine a useful dimension-uniform bound.
