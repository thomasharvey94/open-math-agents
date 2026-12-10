# When can a repaired bearing trace support a diagnosis?

In twelve public CWRU inner-race recordings, a three-accelerometer predictor preserved the diagnostic marker within 2% in all 36 test windows when the missing blocks were four samples long. With eight-sample blocks it passed in **17 of 36**. Training excluded every recording with the target motor load or target seeded defect size. These results give a maintenance analyst a way to distinguish a promising repair from one that needs an uncertainty check. Each test window contains 21 missing blocks centered on real impacts. The reference is the original recorded trace. [Recording sources](cross-record-sources.json)

## Held-out operating conditions

The twelve files represent four loads and three seeded defect sizes from one rig. The strictest experiment uses the six files that share neither load nor defect size with the target. It fits multivariate ridge regression to drive-end samples using eight trusted drive samples on either side of each block. The three-channel version also uses simultaneous fan and base readings throughout the gap and the same eight-sample margins. The first 32,768 samples per source file supply fitting windows. The 36 target windows, their load, and their defect size are excluded from fitting and threshold calibration. Glitches are placed near strong impacts deliberately. A gap of four samples lasts 0.333 ms at 12 kHz.

| Missing samples per block | Linear interpolation within 2% | Drive-only predictor within 2% | Three-channel predictor within 2% |
|---:|---:|---:|---:|
| 1 | 2 / 36 | 36 / 36 | 36 / 36 |
| 2 | 0 / 36 | 36 / 36 | 36 / 36 |
| 4 | 0 / 36 | 36 / 36 | 36 / 36 |
| 8 | 0 / 36 | 12 / 36 | 17 / 36 |
| 16 | 0 / 36 | 12 / 36 | 3 / 36 |
| 32 | 0 / 36 | 0 / 36 | 2 / 36 |
| 64 | 0 / 36 | 0 / 36 | 2 / 36 |

The three-channel predictor preserved the marker within 1.25% in its worst four-sample test. Some sixteen-sample gaps favored the drive-only predictor. These are retrospective outcomes under injected data loss on one rig. [Gap reconstruction and replay](gaps.py) · [Window-level gap results](gaps.csv)

The separate single-impulse experiment also asks how to locate corrupt samples automatically. With both conditions held out, a threshold equal to the largest prediction residual from the six source calibration segments found all 756 ten-RMS peak-overlap glitches and changed 165 additional samples. On the same 36 original windows with no injected glitches it unnecessarily changed 191 samples. Scaling thresholds by the target trace's median absolute deviation retained all 756 detections but increased those clean-window edits to 474. Both policies preserved the tested marker within 2% on these examples. For smaller two-RMS injections the raw threshold found 410/756 and the scaled threshold found 517/756. Qualified samples and automatically inferred sample locations have different error models. [Transfer study](transfer.py) · [Window-level tagging results](transfer.csv)

## An uncertainty bound for each repaired window

Suppose a separate instrument specification or reference gives a bound on the possible error at each missing sample. Take a proposed real trace $x$ and let $e$ denote its unknown error. The trusted positions have $e_j=0$, and on the missing set $J$ one has $|e_j|\le d_j$. Let $A$ be the circular analytic bandpass that doubles positive 2–4 kHz Fourier bins and zeroes the other bins. Let $B$ select the positive bins within 3 Hz of the diagnosed frequency after a Fourier transform divided by the window length $n$. The reported marker is

$$m=\|B|Ax|\|_2.$$

For $a=Ax$, set $u_i=a_i/|a_i|$ where $a_i\ne0$ and zero elsewhere. Write $Ae=z$ and $b_i=\sum_{j\in J}|A_{ij}|d_j$. The envelope difference is a linear tangent $\operatorname{Re}(\overline u_i z_i)$ plus a nonnegative remainder. For $s=|a_i|>0$ and $q=|z_i|$ its exact remainder is

$$\frac{q^2-(|a_i+z_i|-s)^2}{2s}.$$

When $b_i\le2s$ the remainder is at most $b_i^2/(2s)$. When $b_i>2s$ it is at most $2(b_i-s)$, using $|a_i+z_i|\ge q-s$ for $q>2s$ and the first bound for $q\le2s$. At $s=0$ the bound is $b_i$. Denote the resulting vector by $\rho$. [Lean verification of the scalar inequalities](MarkerBounds.lean)

Let $f=B|a|$ and $w=\operatorname{Re}(B^* f/m)$ for $m>0$. The first-order gradient on missing samples is $g=\operatorname{Re}(A^*(wu))_J$. Put $D=\sum_{j\in J}|g_j|d_j$. The unknown marker lies in $[m-L,m+U]$, where

$$
L=D+\sum_i\max(-w_i,0)\rho_i,\qquad
U=D+\sum_i\max(w_i,0)\rho_i+\frac{G\sum_j d_j^2}{4nm}.
$$

Here $G$ bounds the squared gain of $A$ on the real missing samples. We use the smaller of 2 and the maximum absolute row sum of the real Gram matrix restricted to $J$. Parseval gives the first bound because the analytic band selects only one side of the real signal spectrum and doubles it. The row-sum bound follows from the symmetric Gram matrix. The outer norm tangent has a nonnegative remainder bounded by $\|\Delta f\|^2/(2m)$. Selecting only positive, non-DC, non-Nyquist bins of the **real** envelope change gives $\|\Delta f\|^2\le \|Ae\|^2/(2n)$ by conjugate symmetry. These facts give the displayed interval. If $L<m$, the maximum relative error against any admissible true marker is at most the larger of $L/(m-L)$ and $U/(m+U)$.

## An outward-rounded test

The table gives a single componentwise uncertainty radius that qualified **all 36** windows at each block length. Each radius multiplies that repaired window's own RMS. All missing values within a box may vary simultaneously and may have correlated errors. The final column uses the saved original signals to check retrospectively whether the true reconstruction errors actually fit.

| Gap length | Allowed error at each missing sample | Largest certified upper bound on relative marker error | Windows with original inside the assumed box |
|---:|---:|---:|---:|
| 1 | 1.19 × RMS | < 1.988% | 36 / 36 |
| 4 | 0.43 × RMS | < 1.977% | 0 / 36 |
| 8 | 0.225 × RMS | < 1.949% | 0 / 36 |

For isolated corruptions, every original fell inside the independently checked uncertainty box and every box qualified. Four-sample repairs met the observed marker tolerance in all 36 cases, but none of their actual error vectors fit the common box. Successful retrospective repair alone does not establish an unconditional tolerance for the next trace. The floating-point sensitivity study additionally constructs explicit perturbations that violate 2%, and gives per-window sufficient and failing radii. The rigorous replay uses 100-bit Arb interval arithmetic for the FFTs, moduli, derivatives and endpoint inequalities, treating the supplied repaired binary samples as exact. It certifies the marker for those inputs; the regression and choice of missing positions define the examples. [Interval replay](interval_replay.py) · [Sensitivity calculation](marker_interval.py) · [Witness construction](qualify.py) · [Window-level sensitivity results](qualification.csv) · [Arb transform documentation](https://python-flint.readthedocs.io/en/latest/acb.html)

Use the cache from the [original twelve-record replay](cross-record.md). Run each of the following from this directory. The interval replay additionally requires python-flint 0.9.0. The other Python programs use NumPy, SciPy and threadpoolctl.

~~~sh
python -I transfer.py /path/to/cache
python -I gaps.py /path/to/cache
python -I qualify.py /path/to/cache
python -I interval_replay.py /path/to/cache
bash check-marker-lean.sh /path/to/pinned-mathlib-project
~~~
