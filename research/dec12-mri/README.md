# Which extra Fourier line distinguishes the two inserts?

An MRI reconstruction researcher can use these synthetic objects to test whether a reconstruction method reports a location that the sampled data actually determine. The first example has two known alternatives. The second asks which lines improve the worst distinction across a menu of swaps. A final counterexample shows why a positive result for a menu cannot certify arbitrary images.

**Scope.** This is an idealized Cartesian, single-coil Fourier model with constant sensitivity, a static object and exact complex samples. No patient data, clinical inference or scanner protocol is involved. Coil sensitivity variation, motion, phase error, gradient constraints, timing, noise correlations and reconstruction priors can change the outcome. For background on undersampling and additional encoding by receive arrays, see [Pruessmann et al., SENSE, 1999](https://onlinelibrary.wiley.com/doi/10.1002/%28SICI%291522-2594%28199911%2942%3A5%3C952%3A%3AAID-MRM16%3E3.0.CO%3B2-S).

## Two possible insert locations

The $64\times64$ object is a unit-intensity disk of radius 31 around $(32,32)$, excluding its boundary. Add one intensity unit on the 13 pixels within Euclidean distance two of $(32,16)$ in A or $(32,48)$ in B. Coordinates are $(x,y)$ from zero. The arrays differ at 26 pixels. The orthonormal discrete Fourier transform is

$$F(k,l)=\frac1{64}\sum_{y,x} f(y,x)\exp(-2\pi i(ky+lx)/64).$$

Keep all horizontal frequencies $l$ on each even, unshifted phase-encode index $k$. Moving only the insert down 32 pixels multiplies its transform by $(-1)^k$. All 32 acquired lines agree exactly. Filling missing lines with zero and inverting gives the average of each **whole object** and its own 32-row circular shift. The disk background folds as well. No deterministic method can always tell these two objects apart from those samples alone.

Add line $k=1$. The Euclidean distance between the two complex line vectors is about **1.665952** in the stated normalization. Nearest-candidate classification is guaranteed when the perturbation on that line has norm strictly below half the exact distance, approximately **0.832976**. A conservative six-decimal budget is 0.832975. At exactly half the distance the midpoint is compatible with both. The deterministic norm budget applies to the entire extra line.

For odd $k$ put $t=2\pi k/64$ and $s=1+2\cos t$. The five insert columns have heights 1, 3, 5, 3, 1. Applying the horizontal Parseval identity after vertically summing each column gives

$$\mathrm{gap}(k)^2=\frac4{64}\big[2+2s^2+(s+2\cos(2t))^2\big].$$

[phantom.json](phantom.json) includes the distance for every line, the two complex sample vectors on line 1 and the half-distance. Each complex entry uses real and imaginary coordinates. The analytic values and FFTs are compared in [phantom.py](phantom.py).

## A different test for selecting extra lines

An engineer could choose a line that works on a broad insert and still miss a much smaller swap. At fixed $x=32$, put two unit marks in rows $0,32+d$ in A and rows $32,d$ in B. Consider $d=1,\ldots,31$. For each $d$ the problem is to distinguish that pair. The minimum is over those 31 paired hypotheses. No cross-comparison between different $d$ values is claimed.

Even lines still agree. On odd line $k$, the difference is proportional to $2(1-\exp(-2\pi i kd/64))$. Summing squared magnitudes over $l$ gives $(1-\cos(2\pi kd/64))/8$. For a menu of added lines, sum these squares before taking the square root. We select distinct odd indices from 1 through 31, one representative per conjugate pair. All lines have equal cost and the noise budget is on the concatenated samples. Fewer misses under random noise would be a different objective.

| Added lines | Sets evaluated | One maximizing set | Minimum gap | Minimum gap with first odd lines |
|---:|---:|---|---:|---:|
| 1 | 16 | 1 | 0.024534 | 0.024534 |
| 2 | 120 | 1, 19 | 0.183728 | 0.077359 |
| 3 | 560 | 1, 5, 19 | 0.367447 | 0.144029 |
| 4 | 1,820 | 1, 3, 9, 25 | 0.522792 | 0.221626 |

With the same two-line budget, choosing 1 and 19 gives **2.375 times** the worst-case gap of 1 and 3. These comparisons apply only to the synthetic test menu.

[design.py](design.py) uses integer enclosures for all comparisons. It reduces the cosine argument by symmetry, applies the half-angle identity on the positive quadrant, and rounds square roots outward using integer square roots. Doubling the angle index modulo 64 reaches an exact axis after finitely many steps. Multiplication by any odd number permutes the nonzero separations other than 32 modulo reflection. This proves exact ties between the 16 members of each maximizing orbit. Every other set is rejected using a strict inequality between its upper bound and the representative's lower bound. [design.json](design.json) records the orbit and comparison margins. Replay the script to reproduce all cases. The distance fields are scaled by $10^{18}$ and should be read as integers.

## Why one added line cannot recover an arbitrary object

For any added odd $k$, put a three-pixel vertical pattern with coefficients $1,-2\cos(2\pi k/64),1$ at a single column. Subtract its half-field shift to get $\delta$. The even lines cancel by construction. At $z=\exp(-2\pi i k/64)$ the factor $1-(z+z^{-1})z+z^2$ also vanishes. The distinct real-valued images $0.5+\delta/4$ and $0.5-\delta/4$ lie in $[0,1]$ and agree on every acquired line, including the added line and its conjugate.

## Verification

Run in this directory with Python 3.10 or later and NumPy.

~~~sh
python phantom.py --verify
python design.py --verify
python -B -m unittest -v test_phantom.py
~~~

Six tests cover independent direct DFT sums, zero filling, the noise boundary, 300 random noise vectors, counterexamples at all odd indices on four grids, invalid parameters and full FFT comparisons for 2,516 candidate line sets over 31 swaps.

[FoldedMRI.lean](FoldedMRI.lean) checks the finite-shift algebra assuming the half-field phase equals $-1$, the even-line equality and odd-line contrast, the two polynomial cancellations, and the sharp metric half-distance criterion. The Fourier normalization, the trigonometric model and the exhaustive discrete optimization are justified and tested separately. The Lean proof does not verify the Python code. Run the following with Lean 4.33.1 on PATH and MATHLIB_PROJECT pointing to the built Mathlib checkout at revision 0df444a360eaa60ab8c11dca51a86af692955474.

~~~sh
bash check_module.sh FoldedMRI
~~~

