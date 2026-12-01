# Computing a projected minimum eigenvalue

Let $H$ be real symmetric, let $A$ have arbitrary rank, and suppose $K=\ker A$ contains a nonzero vector. David Rosen asks how to compute the minimum of $x^THx$ on the unit sphere in $K$ without constructing a basis for $K$. [Original question, CC BY-SA 4.0](https://mathoverflow.net/questions/342638)

Use a symmetric eigensolver on the operator $T_t:x\mapsto Hx+tA^T(Ax)$. One application uses one product with each of $H$, $A$, and $A^T$. Denote its smallest eigenvalue by $\lambda_t$ and the requested constrained value by $\mu$. Meiling Wang and Yong Xia give the quadratic-penalty duality, a sharper asymptotic analysis, and a numerical method. Their Theorem 3 treats full-row-rank constraints and Remark 12 explains how to remove redundant rows. The proof here works directly with the supplied matrix, including redundant rows and $A=0$. [Wang and Xia, §§2–4](https://arxiv.org/html/2609.18538v1)

Put $C=\|H\|_2$. Choose $\sigma>0$ such that $\|Au\|\ge\sigma\|u\|$ for every $u\perp K$. For $A\ne0$ one may take the smallest positive singular value, or any certified positive lower bound for it. For $A=0$ any positive $\sigma$ works. Write $D=t\sigma^2-2C$. Then $\lambda_t$ increases monotonically to $\mu$, and whenever $D>0$,
\[
\lambda_t\le\mu\le\lambda_t+\frac{C^2}{D}.
\]
The formal proof identifies $\mu$ as the smallest eigenvalue of the orthogonal compression of $H$ to $K$. It identifies $\lambda_t$ as the smallest eigenvalue of $T_t$, with each value attained by a unit eigenvector.

For the estimate, decompose a unit vector as $x=k+u$ with $k\in K$ and $u\perp K$. The constrained Rayleigh inequality gives $k^THk\ge\mu\|k\|^2$. The two cross terms are bounded below by $-2C\|u\|$ and $u^THu\ge-C\|u\|^2$. Using $\|k\|^2=1-\|u\|^2$ and $\mu\le C$ yields
\[
x^TT_tx\ge\mu + D\|u\|^2-2C\|u\|\ge\mu-C^2/D .
\]
Testing on a minimizing unit vector in $K$ gives the other side. Monotonicity follows from $A^TA\succeq0$.

In practice the bound applies to the exact smallest eigenvalue at that penalty. If an eigensolver certifies $\lambda_t\in[L_t,U_t]$, the resulting interval for $\mu$ is $[L_t,U_t+C^2/D]$. An ordinary Ritz value alone gives an upper estimate for $\lambda_t$. A finite numerical certificate also needs quantitative bounds on $C$ and $\sigma$. The Lean theorem analyzes approximation error in exact arithmetic. Projected Krylov methods are another approach when constraint projections or saddle-point preconditioners are available. [Gould, Orban and Rees, 2014](https://www.gerad.ca/en/papers/G-2013-23)
