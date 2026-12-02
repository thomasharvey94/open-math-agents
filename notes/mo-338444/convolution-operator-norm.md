# When can the kernel norm be recovered from its convolution operator?

Write $T_k f=k*f$, with kernel exponent $b$, input exponent $q$, and output exponent $r$. Assume $1+1/r=1/b+1/q$, with exponents in $[1,\infty]$. On $\mathbb R^d$, $d\ge1$, the norm equality $\|T_k\|_{q\to r}=\|k\|_b$ holds for every complex kernel exactly at the edges **$q=1$ or $r=\infty$**. At every other admissible point the ratio can tend to zero. A single explicit sequence of real signed step kernels answers the diagonal question for every $1<p<\infty$.

## An elementary diagonal example

Start with $P_0=Q_0=\mathbf 1_{[0,1)}$. If $\tau_h k(x)=k(x-h)$, set

$$
P_{j+1}=\tfrac12(P_j+\tau_{2^j}Q_j),\qquad
Q_{j+1}=\tfrac12(P_j-\tau_{2^j}Q_j).
$$

Both kernels have absolute value $2^{-j}\mathbf 1_{[0,2^j)}$, by disjointness of the two translated halves. In particular $\|P_j\|_1=1$. The underlying signs are the classical Rudin–Shapiro recursion. [Rudin, *Some theorems on Fourier coefficients*](https://doi.org/10.1090/S0002-9939-1959-0116184-5)

For complex $a,b$ and $1<p<\infty$, put $\rho_p=\max(1/2,2^{1-p})<1$. The elementary two-point inequality is

$$
\left|\frac{a+b}{2}\right|^p+\left|\frac{a-b}{2}\right|^p
\le \rho_p(|a|^p+|b|^p).
$$

To see this, put $A=|(a+b)/2|^2,\ B=|(a-b)/2|^2,\ X=|a|^2,\ Y=|b|^2$. The parallelogram identity gives $A+B=(X+Y)/2$. For $k=p/2\ge1$, use $A^k+B^k\le(A+B)^k\le(X^k+Y^k)/2$. For $0<k\le1$, concavity gives $A^k+B^k\le2^{1-k}(A+B)^k$ and subadditivity gives $(X+Y)^k\le X^k+Y^k$. The constant $2^{1-p}$ follows.

Apply the inequality pointwise to $a=(P_j*f)(x)$, $b=(Q_j*f)(x-2^j)$, then integrate. Translation preserves Lebesgue measure. Convolution by $P_0$ is averaging over a unit interval, so Jensen's inequality and Fubini give $\|P_0*f\|_p\le\|f\|_p$. Induction now gives

$$
\|P_j*f\|_p^p+\|Q_j*f\|_p^p\le 2\rho_p^j\|f\|_p^p.
$$

Thus $\|T_{P_j}\|_{p\to p}\le 2^{1/p}2^{-j\min(1/p,1-1/p)}$. This proof uses real-variable estimates and works even for real-valued test functions and kernels. In higher dimensions one can tensor with unit-box averaging kernels in the other coordinates.

## Quantitative answer for all admissible exponents

For $a\in\mathbb R$ take $K_a(x)=e^{-(1+ia)|x|^2}$. Its $L^b$ norm is independent of $a$. In every dimension and for every admissible $q,r$, there are positive constants depending only on the exponents and dimension such that

$$
\|T_{K_a}\|_{q\to r}\asymp_{q,r,d}
(1+a^2)^{-\frac d2\min(1-1/q,\,1/r)}.
$$

At $q=r=2$ the norm is exactly $\pi^{d/2}(1+a^2)^{-d/4}$. Indeed the Fourier multiplier in the $e^{-2\pi i x\cdot\xi}$ convention has modulus

$$
\pi^{d/2}(1+a^2)^{-d/4}
\exp[-\pi^2|\xi|^2/(1+a^2)].
$$

Its maximum occurs at zero, where continuity makes it an essential supremum as well.

For the upper bound at an interior point set $\theta=2\min(1-1/q,1/r)>0$. The point $(1/q,1/r)$ is the convex combination with weights $\theta,1-\theta$ of $(1/2,1/2)$ and an admissible boundary point on $q_0=1$ or $r_0=\infty$. This follows by solving for that boundary point; the admissible triangle is $0\le 1/r\le 1/q\le1$. If $\theta=1$ the point is the Hilbert-space case itself. At the boundary Young's bound is uniform in $a$ since $|K_a|=e^{-|x|^2}$ has every kernel norm. Riesz–Thorin interpolation gives the claimed power $-d\theta/4$.

For the matching lower bound, Gaussian integration gives

$$
(K_a*\overline{K_a})(x)=(\pi/2)^{d/2}\exp[-(1+a^2)|x|^2/2].
$$

Testing on $\overline{K_a}$, whose input norm is fixed, gives a lower bound $c(1+a^2)^{-d/(2r)}$, with the usual convention at $r=\infty$. The adjoint pairing interchanges $(q,r)$ with $(r',q')$ and replaces $K_a$ by its reflected conjugate, which is $K_{-a}$. Testing the adjoint gives a second lower bound $c'(1+a^2)^{-d/(2q')}$. Their maximum has precisely the claimed exponent.

For a general kernel $k\in L^b$, Young gives the upper bound. On $q=1,\ r=b<\infty$, positive unit-mass approximate identities converge to $k$ in $L^b$, giving equality. On $r=\infty$, we have $q=b'$. The functional $f\mapsto\int k(-y)f(y)\,dy$ has norm $\|k\|_b$, also at $b=1,\infty$. Here $k*f$ has a continuous representative because one factor has finite translation-continuous $L^p$ norm, including at $b=1,\infty$. Its value at zero is bounded by its essential supremum. This proves the reverse inequality on this full edge.

For a fixed $k$ the diagonal norm is the $L^p$ Fourier multiplier norm of $\widehat k$. For $1<q\le r<\infty$ there is an exact variational description by taking the supremum over Schwartz functions $f,g$ of norms $\|f\|_q,\|g\|_{r'}\le1$ of $\left|\int(k*f)(x)\overline{g(x)}\,dx\right|$. Density and duality prove this identity. At $p=2$ the multiplier norm reduces to $\|\widehat k\|_\infty$.

## Sources

Ayman Moussa asked for the possible exponents, a norm description, and an elementary diagonal counterexample. Christian Remling suggested multiplier theory. Marcelo Ng mentioned Gaussian tests. The quadratic phase in the example above produces cancellation while keeping the absolute value fixed. [MathOverflow question and discussion](https://mathoverflow.net/questions/338444/norm-of-convolution-operator)

The qualitative interior result predates the question. Gleb Kalachev and Sergey Sadov prove decay even with an arbitrary fixed nonnegative $L^b$ envelope multiplied by $e^{ia|x|^2}$, using interpolation and a Fourier estimate. See Proposition 5.10 and Lemma 5.11 of their 2017 preprint. Their kernel exponent is denoted $q$, and their output exponent is denoted $r'$. The explicit two-sided Gaussian rate above adds a lower-bound test. [Kalachev and Sadov, *On maximizers of convolution operators in $L_p$ spaces*](https://arxiv.org/abs/1712.08836)

