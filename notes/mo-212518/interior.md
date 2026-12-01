# An exact coefficient formula and an interior asymptotic for MO 212518

Let $P_n(y)=[x^n]G(x,y)$ for [Nikola Kovachki's generating function](https://mathoverflow.net/questions/212518/asymptotics-of-a-bivariate-generating-function). The original question is licensed under [CC BY-SA 3.0](https://creativecommons.org/licenses/by-sa/3.0/). Its author's answer already gives $a(n,n)\sim 2^n/\sqrt{\pi n}$.

**Exact coefficients.** Start a two-state walk at $0$. A transition $00,01,10,11$ has weight $1,y^2,y,y$, respectively. Its matrix is

$$T(y)=\begin{pmatrix}1&y^2\\ y&y\end{pmatrix}.$$

Summing over the final state gives $P_n(y)=(1,0)T(y)^n(1,1)^t$, as is seen by summing the geometric series in $xT$. A binary word with $q$ ones in $j$ runs contributes degree $q+2j$ if it ends in zero, and $q+2j-1$ if it ends in one. Choose the positive lengths of the $j$ runs and distribute the $n-q$ zeros amongst the gaps. Thus the all-zero word contributes $1$ to $a(n,0)$. For each $1\le j\le q\le n$, the remaining contributions are

| Degree | Contribution to the coefficient |
| --- | --- |
| $q+2j$ | $\binom{q-1}{j-1}\binom{n-q}{j}$ |
| $q+2j-1$ | $\binom{q-1}{j-1}\binom{n-q}{j-1}$ |

The accompanying Lean proof verifies this polynomial identity for every $n$ over every commutative ring. It also supplies a short independent check of the row recurrence in the proposed statement. The coefficient vanishes above $\lceil3n/2\rceil$, so the unrestricted ratio in that statement fails.

**Asymptotic formula.** Put

$$d(r)=\sqrt{(1-r)^2+4r^3},\qquad \lambda(r)=\tfrac12(1+r+d(r)),\quad \mu(r)=\tfrac12(1+r-d(r)).$$

Let $L(t)=\log\lambda(e^t)$ and $c(r)=(1+r^2-\mu(r))/d(r)$. Given $s=k/n$ in $(0,3/2)$, choose the unique $r>0$ satisfying $L'(\log r)=s$. Then

$$a(n,k)=\frac{c(r)\lambda(r)^n}{r^k\sqrt{2\pi nL''(\log r)}}(1+o(1)).$$

The error is uniform when $k/n$ ranges over any compact subinterval of $(0,3/2)$. This analytic argument is separate from the Lean verification of the exact identity.

**Proof.** For $r>0$, the eigenvalues of $T(r)$ are $\lambda,\mu$, with $|\mu|<\lambda$. Its distinct eigenvalues and the initial values $P_0=1$, $P_1=1+r^2$ give $P_n(r)=c(r)\lambda(r)^n+(1-c(r))\mu(r)^n$. Here $c(r)>0$ by positivity of the Perron eigenvectors. This expansion, together with its derivatives, holds in a complex neighborhood of each positive $r$ with an exponentially small relative remainder. The estimates hold uniformly on compact positive intervals.

To justify $L''(t)>0$, assign probability proportional to $r^h$ to each length-$n$ walk of score $h$, with $r=e^t$. The second derivative of $\log P_n(e^t)$ is the variance of $h$. Condition on the states at all even times and, when $n$ is odd, also on the final state. The intermediate states in disjoint two-step blocks are then independent. In every block with both endpoints zero, the two possible scores are $0$ and $3$, with conditional variance $9r^3/(1+r^3)^2$. The expected number of such blocks is bounded below by a positive constant times $n$ for all sufficiently large $n$. Indeed, the probability that positions $j,j+2$ are both zero is

$$\frac{((1,0)T^j)_0\,(T^2)_{00}\,(T^{n-j-2}(1,1)^t)_0}{P_n(r)}.$$

For $j$ and $n-j$ both large, division by the corresponding powers of $\lambda$ gives a strictly positive limit by the Perron eigenprojection. Total variance therefore gives $\liminf n^{-1}\operatorname{Var}(h)>0$, and the differentiated eigenvalue expansion identifies this limit with $L''(t)$. The explicit formula for $\lambda$ gives $L'(t)\to 0$ as $t\to-\infty$ and $L'(t)\to 3/2$ as $t\to+\infty$. This proves existence and uniqueness of the saddle.

Use Cauchy's coefficient formula on $y=r e^{i\theta}$. Away from $\theta=0$ modulo $2\pi$, the spectral radius of $T(r e^{i\theta})$ is strictly smaller than $\lambda(r)$. In fact $|T(r e^{i\theta})^2|\le T(r)^2$ entrywise, and the $(1,1)$ entry in the state numbering $0,1$ is strict because its terms have phases $2\theta$ and $3\theta$. Strict Perron comparison with the positive matrix $T(r)^2$ proves the claim, uniformly off any fixed neighborhood of $0$ on compact $r$-ranges. Those arcs give an exponentially smaller contribution. On the remaining arc the analytic Perron branch satisfies

$$L(t+i\theta)=L(t)+i\theta L'(t)-\tfrac12\theta^2L''(t)+O(|\theta|^3).$$

The coefficient factor $e^{-ik\theta}$ cancels the linear term. Gaussian integration gives the displayed prefactor. Compactness provides a common small arc and a positive lower bound on $L''$ for the uniform conclusion. At $r=1$ the quantities $(\lambda,c,L',L'')$ are $(2,1,1,1/2)$, recovering the author's central asymptotic.
