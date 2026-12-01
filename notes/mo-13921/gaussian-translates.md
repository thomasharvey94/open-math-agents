# An explicit lower bound for signed Gaussian translates

Let $\varphi$ be the standard normal density and set $f=\varphi*\varphi$, the centered Gaussian of variance two. For any $m\geq 1$, any real centers $x_1,\dots,x_m$ and any real coefficients $a_1,\dots,a_m$, one has

$$
\left\|f-\sum_{k=1}^m a_k\varphi(\,\cdot-x_k)\right\|_1
\ \geq\ \frac{\sqrt{2m}}{m+1}\,e^{-\pi m}.
$$

The bound therefore applies to the infimum over both the centers and the coefficients. The question asks specifically about arbitrary real coefficients and gives this Gaussian convolution as its main example. [gondolier's MathOverflow question](https://mathoverflow.net/questions/13921/convergence-rate-in-wieners-approximation-theorem) (2010, CC BY-SA 2.5).

**Prior work.** Ma, Wu and Yang obtain Gaussian-mixture approximation lower bounds through low-rank trigonometric moment matrices. Proposition 2 and their analysis of Gaussian mixing distributions are especially relevant. The argument below uses the same rank obstruction, written as a polynomial vanishing at every center. It applies to signed coefficients because the polynomial annihilates the atoms individually. [Yun Ma, Yihong Wu and Pengkun Yang, *On the best approximation by finite Gaussian mixtures*](https://arxiv.org/abs/2404.08913).

Write $\varepsilon$ for the displayed $L^1$ error and use angular Fourier frequency $t$. The Gaussian characteristic function and the $L^1$ Fourier bound give

$$
\left|e^{-t^2/2}-\sum_{k=1}^m a_ke^{itx_k}\right|
\ \leq\ e^{t^2/2}\varepsilon .
$$

Fix $T>0$, put $s=\pi/T$ and choose a nonzero polynomial $P(z)=\sum_{j=0}^m c_jz^j$ vanishing at $e^{isx_k}$ for all $k$. For $Y$ standard normal, expand $\mathbb E|P(e^{isY})|^2$ using frequency differences $(i-j)s$. Since the atomic contribution is exactly zero, the last bound and Cauchy–Schwarz yield

$$
\mathbb E|P(e^{isY})|^2
\ \leq\ e^{(ms)^2/2}\varepsilon\left(\sum_j|c_j|\right)^2
\ \leq\ e^{(ms)^2/2}\varepsilon(m+1)\sum_j |c_j|^2.
$$

Over $[-T,T]$ the Gaussian density is at least $\varphi(T)$. This interval is one full period, so orthogonality gives the reverse bound $2T\varphi(T)\sum_j|c_j|^2$. Cancel the positive coefficient sum. The resulting estimate is valid for every $T>0$,

$$
\varepsilon\ \geq\ \frac{2T}{(m+1)\sqrt{2\pi}}\,
\exp\!\left(-\frac{T^2}{2}-\frac{m^2\pi^2}{2T^2}\right).
$$

Taking $T=\sqrt{\pi m}$ gives the stated bound. For $m=0$ the exact error is one.

**Other mixing densities.** The same proof applies to the source's more general $f=g*\varphi$. If $g$ is a probability density and $g\geq b>0$ almost everywhere on any interval of length $2T$, replace $\varphi(T)$ in the period estimate by $b$. Using $\widehat f(t)=\widehat g(t)e^{-t^2/2}$ gives

$$
\left\|g*\varphi-\sum_{k=1}^m a_k\varphi(\,\cdot-x_k)\right\|_1
\ \geq\ \frac{2Tb}{m+1}\exp\!\left(-\frac{m^2\pi^2}{2T^2}\right).
$$

The location of the interval does not affect the orthogonality integral. Every continuous probability density admits some $T,b>0$, since it is positive at some point. This gives a strictly positive bound for every fixed $m$. The sharper exponential-in-$m$ Gaussian estimate uses Gaussian decay to let $T$ grow with $m$.

The standalone file `GeneralGaussianTranslates.lean` verifies this extension using convolution of probability measures to identify the target density up to equality almost everywhere. Its final theorem takes the infimum over all signed coefficients and all centers.
