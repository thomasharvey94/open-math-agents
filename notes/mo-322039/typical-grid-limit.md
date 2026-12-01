# A Gaussian displacement limit for most sites of the square grid

Let $n=k^2$ and use exactly the endpoint-inclusive grid and the uniform sample in Gilles Mordant's question. Write $Y_g$ for the sample point optimally assigned to the deterministic grid site $g$, and $a_n=\sqrt{n/\log n}$. For the law over the random sample,
\[
 \frac1n\sum_{g\in G}d_{\rm BL}\!\left(\mathcal L(a_n(Y_g-g)),
             \mathcal N(0,I_2/(8\pi))\right)\longrightarrow0 .
\]
Here $d_{\rm BL}$ tests functions bounded by 1 with Lipschitz constant at most 1. Thus the fraction of sites whose law differs from the stated normal by any fixed tolerance tends to zero. For a single fixed observation conditioned to be assigned to $g$, exchangeability gives exactly the law of $Y_g$. In addition, the empirical histogram of normalized displacements within one random matching converges weakly in probability to the same normal law. These conclusions permit exceptional sequences of prescribed grid sites. In particular, at a corner the displacement stays in a quadrant under every positive scalar rescaling. [Original question](https://mathoverflow.net/questions/322039) · [Caracciolo and collaborators’ grid–Poisson setting](https://air.unimi.it/bitstream/2434/292977/2/p162.pdf)

## Transfer from continuum to grid

Write $Q=[0,1]^2$ with uniform probability $m$, and $\mu_n$ for the sample's empirical measure. Let $T$ be the optimal map from $m$ to $\mu_n$, and write $W=\|T-\mathrm{id}\|_{L^2(m)}$. Divide $Q$ into $k^2$ equal squares, and send the square with index $(i,j)$, starting at zero, to $(i/(k-1),j/(k-1))$. This map $g(x)$ differs from $x$ by at most $\delta=\sqrt{2}/k$. The map $S(x)=Y_{g(x)}$ has the same output distribution as $T$. Let $C_S=\int|S-x|^2$ and $C_T=W^2$. By the Wasserstein triangle inequality the optimal grid cost has square root at most $W+\delta$. A second triangle inequality in $L^2$ gives $0\le C_S-C_T\le 4\delta W+4\delta^2$.

Let $t=(\log n)^4/n$ and solve $-\Delta f=P_t\mu_n-1$ on $Q$ with Neumann boundary conditions. Set $w=\nabla f$, and fix the good event $\|D^2f\|_\infty\le 1/\log n$. Theorem 1.3 of Ambrosio–Glaudo–Trevisan covers the square and gives $\mathbb E[\mathbf1_{\rm good}\int|T-x-w(x)|^2]=o(\log n/n)$. On this event the exponential map in their statement is $x+w(x)$ in the Euclidean square. Their Section 4 gives probability tending to one for the good event and $\mathbb E W^2=O(\log n/n)$. [Ambrosio–Glaudo–Trevisan, Theorem 1.3 and Section 4](https://arxiv.org/pdf/1903.12153)

On the good event Taylor-expand $f(S)-f(x)$ and $f(T)-f(x)$ at $x$. Their integrals agree because $S$ and $T$ have the same output measure. Subtract the expansions and use the Hessian bound on each remainder to obtain
\[
 \int|S-x-w|^2 \le \int|T-x-w|^2+C_S-C_T+
          (C_S+C_T)/\log n.
\]
The expectation of the right side, restricted to the good event, is $o(\log n/n)$. Since $|w(g(x))-w(x)|\le\delta/\log n$ there, $a_n\delta\to0$, and the complement has probability tending to zero, this proves
\[
 \frac1n\sum_g \mathbb E\min\{2,\;a_n|Y_g-g-w(g)|\}\longrightarrow0 . \tag{1}
\]
No continuity of the discrete assignment is required.

## The one-point Gaussian law of the regularized field

For a deterministic interior site $x$, write
\[
 w(x)=\frac1n\sum_{j=1}^n K_t(x,X_j),\qquad
 K_t(x,y)=\int_t^\infty \nabla_x p_s(x,y)\,ds,
\]
where $p_s$ is the Neumann heat kernel. The summands are independent and have mean zero because the kernel preserves constants. On every closed interior square $Q_\eta=[\eta,1-\eta]^2$, the Euclidean singular part is
\[
 K_t(x,y)=-\frac{x-y}{2\pi|x-y|^2}
             \big(1-e^{-|x-y|^2/(4t)}\big)+O_\eta(1).
\]
For completeness, reflect the one-dimensional heat kernel at both endpoints and take the product over coordinates. For $0<s\le1$, all images other than the identity remain at distance at least $\eta$ when $x\in Q_\eta$. Their differentiated Gaussian sums are bounded by $C_\eta s^{-2}e^{-c_\eta/s}$, integrable at zero. For $s\ge1$ the differentiated Neumann cosine series decays exponentially. Integrating the free Gaussian derivative from $t$ to infinity gives the displayed principal term; subtracting its $s\ge1$ part costs $O(1)$. The formulas and Neumann construction are also given in Appendix B of Ambrosio–Glaudo. [Neumann kernel on the square](https://arxiv.org/pdf/1810.07002)

The kernel is $O_\eta(t^{-1/2})$ in supremum norm and bounded in $L^1(dy)$ uniformly in $t$. Integrate the square of its singular part over a fixed disk about $x$. The angular integral of $\theta\theta^\top$ is $\pi I_2$, and
\[
 \int_0^{\eta/2}(1-e^{-r^2/(4t)})^2\,\frac{dr}{r}
       =\tfrac12\log(1/t)+O_\eta(1).
\]
Cross terms with the bounded remainder and contributions outside the disk are bounded. The covariance for one summand is consequently $(8\pi)^{-1}\log(1/t)I_2+O_\eta(1)$. In $a_nw(x)$ each centered summand has norm at most $O_\eta((nt\log n)^{-1/2})=o(1)$ and $\log(1/t)/\log n\to1$. The triangular-array central limit theorem proves convergence to $\mathcal N(0,I_2/(8\pi))$, uniformly in $d_{\rm BL}$ for $x\in Q_\eta$: the estimates hold for every sequence $x_n$ in that compact square. The fraction of grid sites outside $Q_\eta$ is $O(\eta)+o(1)$. Apply (1), then let $\eta$ decrease to zero.

## Conditional densities

The finite conditional density at each site is log-concave: it is proportional to the volume of a fiber of a convex assignment polytope. Brunn–Minkowski makes a positive power of this volume concave on its support. Translation and rescaling preserve log-concavity. For log-concave densities converging weakly to a nondegenerate Gaussian, the densities converge in $L^1$ and, for their upper semicontinuous versions, uniformly. [Finite-grid polytope formula](matching-density.md) · [Cule and Samworth, Proposition 2](https://arxiv.org/pdf/0908.4400)

Consequently the **mean total variation distance of the site laws from the Gaussian tends to zero**. Indeed if that distance exceeds a fixed tolerance at a positive fraction of sites along a subsequence, one can choose among those sites a sequence with bounded-Lipschitz distance tending to zero, contradicting the log-concave convergence theorem. Total variation is bounded by one, so convergence in proportion gives convergence in mean. Uniform density convergence holds in proportion by the same selection argument. This concerns densities over repeated samples at each deterministic site; the within-sample histogram below is atomic.

## The histogram within a single sample

At two deterministic points $x,x'$ a fixed positive distance apart in $Q_\eta$, the cross covariance of $K_t(x,X)$ and $K_t(x',X)$ is $O(1)$ uniformly as $t\downarrow0$. Split the square into disks about the two points and their complement: on either disk only one factor has a singularity, and its $L^1$ norm stays bounded. Thus the normalized fields at any such pair converge jointly to independent copies of the Gaussian, by the same triangular-array argument in four dimensions. For bounded Lipschitz $\psi$, the variance of $n^{-1}\sum_g\psi(a_nw(g))$ is the mean covariance over pairs of sites. Pairs close to the boundary or to one another have vanishing proportion as the distance threshold decreases. On the remaining pairs the covariances converge uniformly to zero. This proves convergence in probability for each bounded Lipschitz test function. Estimate (1) transfers it to the histogram of the actual assignment. A countable convergence-determining class yields weak convergence in probability.

## Second moments and Wasserstein convergence

The same statements hold with squared quadratic Wasserstein distance in place of bounded-Lipschitz distance, in mean. Indeed the square root of the discrete mean squared displacement differs from $W$ by at most $\delta$ by the Wasserstein triangle inequality. Since $a_n^2\mathbb E W^2\to1/(4\pi)$ and $a_n\delta\to0$, the expected normalized second moment of the grid displacement also tends to $1/(4\pi)$. This is exactly the trace of the Gaussian covariance. The averaged laws converge weakly, so convergence of their second moments implies uniform integrability of their squared norms.

To pass to the sitewise assertion, project onto a ball of radius $R$. On the ball, weak convergence and quadratic Wasserstein convergence are equivalent, uniformly over the compact space of probability laws. Projection is 1-Lipschitz, so the average squared Wasserstein distance of the projected site laws from the projected Gaussian tends to zero for each fixed $R$. Removing projection costs at most the averaged second-moment tail and its Gaussian counterpart, both tending to zero as $R\to\infty$. The same truncation applied to the empirical histogram uses weak convergence in probability on the ball and the identical expected tail estimate. Thus both the average over site laws and the expected squared distance of the random histogram tend to zero.

## A bound uniform over every site

A separate deterministic estimate shows that even the worst site has unscaled displacement converging to zero. Put $L=\max_g|Y_g-g|$ and choose a maximizing site $g$. Write $v=Y_g-g$. For every site $g'=g+a$ within $L/8$ of the midpoint $g+v/2$, set $w'=Y_{g'}-g'$. Comparing with the assignment that swaps these two outputs gives $\langle a,a+w'-v\rangle\ge0$. Therefore
\[
 \langle a,w'\rangle\ge |v|^2/4-|a-v/2|^2\ge15L^2/64,\qquad
 |a|\le5L/8,\qquad |w'|\ge3L/8.
\]
Inside the square, that midpoint ball contains an axis-aligned square of side $L/16$: choose each coordinate direction towards the farther side of $Q$. If $L\ge32/(k-1)$ this square contains at least $c n L^2$ grid sites for an absolute $c>0$, by counting grid coordinates in each interval. Thus $L^4\le C n^{-1}\sum_g|Y_g-g|^2+C(k-1)^{-4}$. In particular $\mathbb E L^4=O(\log n/n)$. This uniform bound concerns localization at the original scale. It does not assert a microscopic limit at every fixed interior target.
