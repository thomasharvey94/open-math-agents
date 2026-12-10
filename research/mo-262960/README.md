# Finite-state Markov approximation of a fractional diffusion

[MathOverflow 262960](https://mathoverflow.net/questions/262960) asks how to approximate a scalar fractional-noise diffusion with a finite-state continuous-time Markov chain and how to obtain its generator. For any specified continuous solution law on a fixed horizon, a homogeneous chain can sample a quantized path and use an independent Poisson clock to advance through that path. Its real-valued state can encode the template and clock phase with an arbitrarily small perturbation. The construction allows an explicit error bound and can certify multi-period tests.

## Construction and error

Let $X$ be any random continuous real-valued path on $[0,T]$. Take $n\ge1$, $\Delta=T/n$, a value step $h>0$, an integer $K\ge1$, and $R\ge1$ clock phases per sample. Quantize $X(k\Delta)$ down to the nearest multiple of $h$, clipping to $[-Kh,Kh]$, and write $w=(w_0,\ldots,w_n)$ for the template. Use the joint law of the whole template as the initial distribution at phase zero. The generator on $(w,i)$, $0\le i\le nR$, has a transition of rate $\lambda=nR/T$ from each $i<nR$ to $i+1$ within the template, with diagonal $-\lambda$. Phase $nR$ is absorbing. Independent Poisson increments show that $(w,\min(N_{\lambda t},nR))$ is a homogeneous chain with this generator. Equivalently, if $D$ is the matrix of the deterministic successor, its transition matrix is $e^{-\lambda t}\sum_{j\ge0}(\lambda t)^j D^j/j!$. All powers from $D^{nR}$ onward coincide, so the tail multiplies one matrix.

The ordinary readout $w_{\lfloor i/R\rfloor}$ can carry memory. For example, with $R=1$ and two equiprobable templates $(1,0,1)$ and $(-1,0,-1)$, a current zero reveals phase one but the next reading's sign is determined by the observed initial sign. To get an actual real-valued Markov chain $Y$, enumerate the $M$ states and add $h j/(2M)$ to the readout of state $j\in\{0,\ldots,M-1\}$. The tagged value identifies the state and differs from the ordinary readout by less than $h/2$. The generator in scalar coordinates is the same generator with its rows and columns relabeled. Retain the pair or an exact index in software when finite precision would merge two real-valued labels.

Couple the initial template to $X$ and sample the clock independently. The arrival time $A_k$ for phase $kR$ has mean $k\Delta$ and variance $kR/\lambda^2$, since it is the sum of $kR$ independent exponentials of rate $\lambda$. Put $A_0=0$. On the event that all $|A_k-k\Delta|<\eta$, at time $t$ the last completed block $k=\max\{j:A_j\le t\}$ satisfies $|t-k\Delta|\le\eta+\Delta$. Indeed, $A_k\le t$ bounds one direction and $t<A_{k+1}$ bounds the other when $k<n$. At $k=n$, $t\le T$ supplies the endpoint bound. When the path stays within the value grid, each quantization error is at most $h$. Thus for $\omega_X(s)=\sup_{|t-u|\le s}|X(t)-X(u)|$ on $[0,T]$, a union bound and Chebyshev give

$$
 \Pr\{\|Y-X\|_\infty>\varepsilon+3h/2\}
 \le \Pr\{\|X\|_\infty>Kh\}
   + \Pr\{\omega_X(\eta+\Delta)>\varepsilon\}
   + \frac{T^2(n+1)}{2nR\eta^2}.
$$

The bound is for the coupled processes, with suprema measurable by dense evaluations of their continuous or right-continuous paths including the terminal endpoint. Taking $h=1/n$, $K=n^2$, $\eta=T/\sqrt n$ and $R=n^2$ gives uniform convergence in probability on the horizon. This also yields convergence in distribution in the Skorokhod $J_1$ topology. For a strict finite-time threshold event, convergence of its probability follows whenever the limiting process puts zero mass on its event boundary. The benchmark below bounds the event directly, including possible equality with a threshold in the discrete replay.

### Connection to the coefficients

The generic construction applies to every continuous solution law once its interpretation, initial law, and finite-horizon coefficients/noise law specify it. Under the following assumptions one can build templates without a prior sampler of the solution. Let $H\in(0,1)$, take fixed $x_0$, and suppose $\sigma$ is smooth and bounded above and below by positive constants. Set $G(x)=\int_{x_0}^{x}1/\sigma(z)\,dz$ and let $b=(\mu/\sigma)\circ G^{-1}$ be globally Lipschitz with constant $L$. A scalar geometric solution is specified by

$$
  Z(t)=B^H(t)+\int_0^t b(Z(s))\,ds,\qquad X(t)=G^{-1}(Z(t)).
$$

For smooth drivers the chain rule gives the requested differential equation. For continuous drivers, the integral equation has a unique continuous solution by Picard iteration on short subintervals and concatenation. As $(G^{-1})'=\sigma\circ G^{-1}$, Grönwall bounds the sup-norm error between solutions under two drivers by $\|\sigma\|_\infty e^{LT}$ times their drivers' sup-norm difference. The definition therefore extends the smooth-driver equation by uniform limits of polygonal drivers. At $H=1/2$ it uses the Stratonovich convention. For the Itô convention one can use the corrected drift $\mu-\sigma\sigma'/2$ if the same assumptions hold for the corrected coefficients.

On a separate driver grid, sample the centered Gaussian vector with covariance $C(s,t)=(s^{2H}+t^{2H}-|t-s|^{2H})/2$ and round it or compute the probabilities of its rounding cells by Gaussian rectangle integration. Linearly interpolate the rounded vector, then solve the displayed integral equation for each template and evaluate at the chain grid times. For driver quantization step $h_B$, an unclipped polygon differs from the true driver by at most $h_B+\omega_{B^H}(\Delta_B)$ when driver mesh size is $\Delta_B$. Grönwall transfers that error before applying the clock bound to the resulting continuous template paths. This method uses $\mu,\sigma$ to propagate the templates and the joint Gaussian law to weight them. The simple successor rates depend only on the clock parameters. One-point marginals or local coefficients alone cannot determine the joint template weights. For example, additive fractional noise at distinct Hurst indices uses the same drift and diffusion coefficients but has distinct adjacent-increment covariances. Carmona and Coutin describe an alternative representation of fractional Brownian motion as a functional of an infinite-dimensional Markov process, which motivates finite-factor methods. [Carmona and Coutin, *Fractional Brownian Motion and the Markov Property*](https://arxiv.org/abs/math/9809123)

The chain may have up to $(nR+1)(2K+1)^{n+1}$ states. Storing observed or sampled templates and simulating clocks symbolically avoids this full enumeration, but computing the template law itself can dominate the cost. A trajectory simulation needs one template and a phase counter. At chosen sample times one can draw independent increments of the Poisson clock or gamma waiting times for whole blocks, avoiding simulation of each intermediate transition. This is a fixed-horizon construction from a specified solution law. The sampled template includes information about the future of that trajectory, and changing the horizon generally changes the template distribution.

## Consecutive low years on the Nile replay

`benchmark/nile.csv` is the public-domain Statsmodels copy of Cobb's annual flow at Aswan for 1871–1970 in $10^8\,\mathrm{m}^3$, SHA-256 `88e97bea7249e5832a85e41aec6ce4b8f7b1b14aae930c8363da7f193286b598`. Give each of the 93 overlapping eight-reading windows equal weight, with piecewise-linear interpolation on $[0,7]$. This defines an empirical distribution for replay. The windows share observations and Cobb studied a changepoint in this record. The probabilities describe this finite dataset under the replay rule. A river forecast would require a specified predictive model and independent validation. [Cobb 1978, Table 1](https://doi.org/10.1093/biomet/65.2.243), [Statsmodels dataset metadata and public-domain notice](https://github.com/statsmodels/statsmodels/blob/main/statsmodels/datasets/nile/data.py)

A risk analyst testing a scenario generator can ask whether more than 20% of the replayed paths contain two consecutive annual values strictly below a candidate threshold, as a trigger for examining a two-year low-flow buffer policy. The benchmark tests this rule against the exact historical window count and the chain approximation. It uses unit value steps and $K=2000$, so clipping is absent. The time grids have 64 or 256 intervals per year. There are at most 85,327,965 state pairs on the coarse grid and 1,365,246,045 on the fine grid if all 93 templates are distinct. The program checks only the eight observation-time intervals for each of the 93 paths, with no state-pair enumeration or Monte Carlo uncertainty in these bounds.

| Threshold | Replay count | Coarse CTMC enclosure | Fine CTMC enclosure | Fine result against 20% |
|---:|---:|---:|---:|:---|
| 700 | 7/93 | [0.075268761, 0.075269502] | [0.075268765, 0.075269458] | Below |
| 750 | 23/93 | [0.172042883, 0.247312385] | [0.247311656, 0.247312350] | Above |
| 800 | 34/93 | [0.344085767, 0.408602588] | [0.365591144, 0.365591838] | Above |

At a fixed integer year $j$, if the independent clock satisfies $|N_{\lambda j}/\lambda-j|<d$, the chain reads a sample from $[\max(0,j-d-\Delta),\min(7,j+d)]$. Year zero is exact before value quantization and tagging. Piecewise-linear extrema on these intervals, floor quantization, and the half-step tag bound yield lower and upper arrays for the annual readings. A template is certain to realize the event on the simultaneous good clock event if its upper bounds realize the excursion. It is excluded on that event if its lower bounds never realize the excursion. If `certain` and `possible` count the corresponding sufficient and necessary templates and $F$ bounds clock failure, independence gives the probability bracket

$$
  \left[(1-F)\frac{\mathrm{certain}}{93},\quad
     \frac{\mathrm{possible}}{93}+F\left(1-\frac{\mathrm{possible}}{93}\right)\right].
$$

The coarse choice is $R=2048,d=1/25$ year and the fine choice is $R=8192,d=1/100$ year. For a Poisson variable of mean $m>0$, the centered moment generating function is $\exp(m(e^t-1-t))$. For $0<t<1$, $e^t-1-t\le t^2/(2(1-t))$ by the power series, and $e^{-t}-1+t\le t^2/2$ by integrating the second derivative on $[0,t]$. Applying the exponential Markov inequality to each tail with $t=u/(m+u)$ gives a two-sided bound $2\exp(-u^2/(2(m+u)))$. Use $m=\lambda j,u=\lambda d$, sum over years 1–7, and enclose each $e^{-x}$ above by $1/\sum_{k=0}^{32}x^k/k!$. The comparison uses exact fractions and the printed decimals round outward.

The script also runs a separate synthetic additive $H=0.75$ test over 2,000 draws with two grid sizes and both 64 and 4096 phases per interval. Cholesky sampling uses the analytic fractional covariance, and gamma block times emulate the embedded clock. On 97 sample points the ordinary grid readout at $R=4096$ gives adjacent-increment mean product $0.00045235$, versus $0.00044037$ analytically and $0.00044502$ from the unclocked sampled paths. Mean maximum error over the sampled times was $0.07120$ at 97 points and $0.12972$ at 33 points. A clock lag can still select the preceding grid point at its successor's nominal arrival time, so reducing the time step matters even at large $R$. These seeded floating-point measurements illustrate the scaling. The exact rational enclosures concern the Nile replay only.

## Reproduction and formal scope

Run from the directory containing this README. Put the pinned Lean toolchain on PATH.

```bash
python benchmark/replay.py
bash formal/check.sh /path/to/pinned-project
bash formal/project_check.sh /path/to/pinned-project /path/to/checker-with-catalog
```

The project Lean pair defines the finite generator and proves its row conditions, proves injectivity of the perturbed readout, and proves the quantitative coupling inequality with a variance sum for random arrival times. The construction above supplies the exponential waiting-time moments, the homogeneous Markov realization, the parameter limiting argument, and the scalar solution interpretation. The replay script implements the separate exact finite-time certificate.
