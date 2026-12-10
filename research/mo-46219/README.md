# How far to edit wavelet coefficients around a spike

[MathOverflow 46219](https://mathoverflow.net/questions/46219) asks how to choose a scale-dependent interpolation window for despiking, and why a small complex Morlet coefficient edit can appear to ruin reconstruction. An impulse leakage bound tells which coefficients the spike can materially change. A reconstruction bound tells how much a coefficient edit can change the signal when the analysis and synthesis are calibrated. Distinguishing a physical transient from a sensor glitch requires extra information about the signal or the measurement.

## A radius with a specified leakage budget

Use the wavelet normalization $W_\psi f(s,b)=s^{-1/2}\int f(t)\overline{\psi((t-b)/s)}\,dt$ for scale $s>0$. A signed point artifact of amplitude $A$ at sample time $t_0$ changes the coefficient by $As^{-1/2}\overline{\psi((t_0-b)/s)}$. Pairing the wavelet with the point mass only requires its value at the location of the mass. For several modeled artifacts the responses add.

For the Mexican hat $\psi(u)=(1-u^2)e^{-u^2/2}$,

$$
 |\psi(u)|\leq(1+u^2)e^{-u^2/2}\leq4e^{-u^2/4}.
$$

The second inequality uses $1+x\le e^x$ at $x=u^2/4$. For a scale-specific tolerance $\varepsilon>0$, the following radius in time units is sufficient:

$$
 r_s = 2s\sqrt{\max\{0,\log(4|A|/(\varepsilon\sqrt s))\}}\quad(A\ne0).
$$

For $|b-t_0|\ge r_s$ the coefficient perturbation has magnitude at most $\varepsilon$. An amplitude bound may replace $|A|$. A smaller radius can be found by solving $(R^2-1)e^{-R^2/2}|A|/\sqrt{s}\le\varepsilon$ for $R\ge\sqrt3$ and taking $r_s=sR$. Beyond $\sqrt3$, the factor $(R^2-1)e^{-R^2/2}$ decreases to zero. For $u^2\ge R^2\ge3$, put $d=(u^2-R^2)/2$. Then $u^2-1=(R^2-1)+2d\le(R^2-1)(1+d)\le(R^2-1)e^d$. This proves the decreasing envelope without differentiating a numerically evaluated wavelet. For a compact burst contained in $|t-t_0|\le a$, replace $|A|$ by its total absolute mass and add $a$ to the radius. For $k$ tagged spikes, each can be assigned $\varepsilon/k$ of the leakage budget outside the union of its windows.

For the real Shannon wavelet $\psi(u)=(\sin(2\pi u)-\sin(\pi u))/(\pi u)$, with $\psi(0)=1$, the envelope is $2/(\pi|u|)$ for $u\ne0$. Thus $r_s=2|A|\sqrt{s}/(\pi\varepsilon)$ suffices for $A\ne0$. This guarantee can demand a much larger window than for the Mexican hat because Shannon's tail decays algebraically. A turning point alone supplies no tolerance unless its height and all later lobes are bounded. The radius bounds contamination outside the window. The interpolation inside the window introduces a separate error that depends on the missing clean coefficients.

Xia and Ni use cross-scale extrema and hypothesis testing to identify spikes in a structural-health monitoring application, followed by an inverse maximum-overlap discrete wavelet transform. The calculations here address the leakage of already tagged artifacts and the stability of the edited inverse. [Xia and Ni, 2018](https://doi.org/10.1177/1550147718819095)

## What the inverse does with a complex edit

When a complex wavelet analysis $W$ is an isometry from the signal Hilbert space to the coefficient Hilbert space, its synthesis is the adjoint $W^*$ and $W^*W=I$. The analysis of the synthesized signal is the orthogonal projection $P=WW^*$ of the edit onto the range of $W$. For edited coefficients $c$ and any reference signal $x$,

$$
 \|c-Wx\|^2=\|c-Pc\|^2+\|W^*c-x\|^2.
$$

Indeed, $c-Pc$ is orthogonal to every $Wx$, and $Pc-Wx=W(W^*c-x)$ has the norm of $W^*c-x$. The term $\|c-Pc\|$ measures the part of the edit that cannot be represented by any signal. In a sampled orthonormal coefficient coordinate, a single edit of magnitude $\delta$ changes the normalized reconstruction by at most $\delta$, including edits to phase. In continuous $L^2$ coefficient space, changing one time–scale point has norm zero. If a reconstruction changes dramatically for a genuinely small coefficient-space perturbation, check the normalization, integration weights, boundary convention and synthesis. Pointwise visual size and total weighted coefficient norm can differ. For uncorrected Morlet, the Gaussian-modulated complex exponential has nonzero mean, so the admissibility convention also matters. The code uses a mean-corrected Morlet kernel. [Daubechies, *Ten Lectures on Wavelets*, chapter 2](https://epubs.siam.org/doi/abs/10.1137/1.9781611970104.ch2)

For periodic discrete convolution channels with frequency responses $H_j(k)$, use the unitary DFT for the norm calculation. The squared frame gain is $G(k)=\sum_j|H_j(k)|^2$. When $G(k)>0$, channels $H_j(k)/\sqrt{G(k)}$ give an isometry by Parseval. With the raw channels, canonical least-squares synthesis at each frequency is $\sum_j\overline{H_j(k)}\,\widehat c_j(k)/G(k)$. This is the normalized adjoint followed by the frequency multiplier $1/\sqrt{G}$. Consequently the raw coefficient perturbation bounds the signal error after multiplication by $1/\sqrt{\min_k G(k)}$. In the benchmark a small all-pass analysis channel guarantees $\min G\ge0.35^2$. The raw channels retain the analytic leakage bounds of their directly sampled wavelet kernels.

If clean samples are trusted, fit the possibly inconsistent edit under the constraint that untagged time samples equal their observations. Let $M$ be the tagged sample set and $V$ map the unknown values at $M$ to their wavelet coefficients. Once the contribution of the fixed samples is subtracted, solve the $|M|\times|M|$ positive-definite Gram system $V^*V u=V^*c_{\rm residual}$ over real samples. Its positivity follows from the frame gain lower bound. For a periodic bank the Gram entries are samples of the inverse DFT of $G$, so the implementation avoids a dense signal-length matrix. This fit preserves every untagged time sample exactly. It may still alter a real impact at a tagged sample. Without an independent flag, a physical impact and an additive glitch can yield the identical single-channel observation. A method required to preserve every clean waveform and remove every additive impulse is impossible.

## Bearing accelerometer check

The case study uses the drive-end channels of the Case Western Reserve University motor-bearing records Normal_0 and IR007_0. The second record is a 12 kHz measurement with a 0.007-inch seeded inner-race defect under nominal no load. The normal example uses sample indices with no physical time-frequency calibration. Each test uses samples 8192 through 24575 in zero-based indexing, with 21 added, signed impulses of amplitude ten times the original block RMS. The original signals serve as interpolation targets. The overlap test deliberately moves the tags to local maxima of the original acceleration magnitude, to test how it behaves at real strong vibration. These tags are known in the benchmark. [CWRU normal data](https://engineering.case.edu/bearingdatacenter/normal-baseline-data), [CWRU seeded faults](https://engineering.case.edu/bearingdatacenter/12k-drive-end-bearing-fault-data)

For IR007_0, the fault marker is the root-sum-square of spectral bins within 3 Hz of the nominal inner-race pass frequency $5.4152\times1797/60\approx162.2$ Hz in the envelope of the 2–4 kHz vibration band. The benchmark uses a fixed frequency range and a periodic FFT. For illustration, a processing acceptance target can require absolute relative marker bias below 2% and exact preservation of trusted samples. The unmodified record defines marker 0.0905020 in the script's normalization. [CWRU bearing frequencies](https://engineering.case.edu/bearingdatacenter/bearing-information)

| Test | Repair | RMS error at tags | RMS error elsewhere | Fault marker bias |
|---|---|---:|---:|---:|
| Normal, spaced | Time-linear | 0.01455 | 0 | — |
| Normal, spaced | Wavelet-linear | 0.08713 | 0.02327 | — |
| Normal, spaced | Wavelet fit with trusted samples fixed | 0.29131 | 0 | — |
| Fault, spaced | Time-linear | 0.25200 | 0 | +0.017% |
| Fault, spaced | Wavelet-linear | 0.28648 | 0.03972 | −1.014% |
| Fault, spaced | Wavelet fit with trusted samples fixed | 0.21105 | 0 | +0.021% |
| Fault, impact overlap | Time-linear | 1.05482 | 0 | −2.457% |
| Fault, impact overlap | Wavelet-linear | 1.11960 | 0.06860 | −10.998% |
| Fault, impact overlap | Wavelet fit with trusted samples fixed | 0.54555 | 0 | −1.234% |

The constrained wavelet fit passes the illustrative overlap check, where ordinary interpolation misses the marker target and unconstrained coefficient editing changes trusted samples. Time interpolation gives the best tagged-sample RMS in the normal record. Even the constrained overlap repair loses part of the true peaks, as its tagged-sample error shows. The single observed channel supplies no validation for untagged glitches or arbitrary unknown impacts. Probe tests using noise injection, equipment status or a separate sensor can supply independent evidence.

The broadest analytic mask edits 7,035 of the 16,384 positions in one channel. Outside the mask, observed artifact leakage is below $6.6\times10^{-10}$ on the fault record against a $2.90\times10^{-4}$ budget. The conservative mask offers margin at the price of discarding more clean coefficients. The unconstrained edited array's distance to the range is about 22% of its norm on the overlap case. In a separate normalized complex Morlet test, changing one coefficient by $2.23607\times10^{-5}$ in magnitude changes the synthesized signal by $8.39145\times10^{-6}$ in Euclidean norm. Both the perturbation certificate and the Pythagorean identity are checked by the script. These numerical checks use floating-point arithmetic. The kernel-checked inequalities are stated over the reals and complex Hilbert spaces.

## Replay and formal scope

Download the two original CWRU files as `97.mat` and `105.mat`. The solver verifies both file hashes. With NumPy and SciPy installed, run from this directory:

```bash
python benchmark/despike.py /path/to/original-records
bash formal/check.sh /path/to/pinned-project
bash formal/project_check.sh /path/to/pinned-project /path/to/checker-with-catalog
```

The Lean pair proves the wavelet tail bounds, real channel-window normalization, and the complex isometry/adjoint energy identity and error estimate. It also proves the impossibility of a universal single-channel repair required to preserve every clean signal. The written analysis specializes the isometry assumption to a normalized convolution bank. The benchmark uses that calibration, analytic masks, and a constrained numerical least-squares solve.

Across twelve recording files and three held-out segments per file, the wavelet repair preserved the inner-race marker within 2% on all 36 peak-overlap tests. Time interpolation did so on two. A reference-trained local predictor reduced the errors further. The same replay measures missed glitches and changes to clean samples under automatic tagging. [Twelve-record validation](benchmark/cross-record.md)

When training excluded the target load and defect size, the three-channel predictor preserved the marker in all 36 four-sample-gap tests and 17 of 36 eight-sample-gap tests. An outward-rounded calculation qualifies the possible marker error from independent bounds on the missing values. [Unseen operating conditions and uncertainty bounds](benchmark/operating-conditions.md)
