# Calibrating a normalized response with 144 complementary mask pairs

A metrologist can use the flat orthogonal frame to recover the relative response of a \(12\times12\) detector or optical target using one aggregate photon counter. Each of the 144 signed masks is displayed as two complementary binary patterns. The method tolerates unknown gain changes between pairs, provided the gain is shared by the two patterns within each pair. For this frame, a known total response also repairs **any one lost pair**. The example below computes the variance cost and the sensitivity to gain drift inside a pair. [Complementary Hadamard normalization in single-pixel imaging](https://pmc.ncbi.nlm.nih.gov/articles/PMC9920283/) · [Cyclic Hadamard masks in a single-pixel instrument](https://www.nature.com/articles/s41467-021-24850-x)

## Pair normalization and shot noise

Let \(A\) contain the flattened masks as rows, \(d=144\), \(AA^{\mathsf T}=dI\), and \(|A_{ij}|=1\). Write \(\pi=x/\sum_j x_j\) for a nonnegative scene normalized to unit total and \(\mu_i=A_i\pi\). With no additive background and a shared unknown gain for pair \(i\), model its two independent photon counts as Poisson with respective means \(g_i(1+\mu_i)/2\) and \(g_i(1-\mu_i)/2\), where \(g_i\) includes the total flux. Conditional on their total \(N_i>0\), the first count is binomial with probability \((1+\mu_i)/2\). The contrast

\[
Z_i=(Y_i^+-Y_i^-)/N_i
\]

therefore has conditional mean \(\mu_i\) and variance \((1-\mu_i^2)/N_i\), independently across pairs. If all pairs are present, \(A^{\mathsf T}Z/d\) is conditionally unbiased. Each pixel variance equals

\[
\frac{1}{d^2}\sum_i\frac{1-\mu_i^2}{N_i}.
\]

Thus unequal gains can still matter through the realized photon totals. Absolute flux needs an independent calibrated measurement. Additive background and read noise require separate calibration and a different variance formula. [Last and Penrose, conditional Poisson splitting](https://www.math.kit.edu/stoch/~last/seite/lectures_on_the_poisson_process/media/lastpenrose2017.pdf#page=15)

For equal received totals \(N\) per pair, the frame's variance is \((1-\|\pi\|_2^2)/(dN)\) in each pixel. A pixel-versus-rest complementary pattern instead gives pixel \(j\) variance \(\pi_j(1-\pi_j)/N\). These designs have the same average variance under that specific equal-total comparison. The frame spreads it evenly and therefore guarantees a worst-pixel variance at most the pixel-versus-rest worst variance. Equal detected totals need not imply equal exposure time, and conventional focused raster scanning uses a different photon budget. [Scotté, Galland and Rigneault, shot-noise comparisons](https://iopscience.iop.org/article/10.1088/2515-7647/acc70b)

## Repairing one failed pair

For an order-\(h\) Hadamard matrix \(H\) with first column all positive, \(H^{\mathsf T}\mathbf1=h e_1\) by column orthogonality. The signed permutation \(P\) sends \(e_1\) to a signed basis vector, so every output mask \(PH^{\mathsf T}\) sums to \(+h\) or \(-h\). Orient each output mask to sum to \(+h\), so \(A\mathbf1=h\mathbf1\). Orthogonality then gives \(A^{\mathsf T}\mathbf1=h\mathbf1\), and hence \(\sum_i\mu_i=h\).

When pair \(\ell\) is lost, put \(Z_\ell=h-\sum_{i\ne\ell} Z_i\) before decoding. The result is conditionally unbiased. Its pixel \(j\) variance is

\[
\frac{1}{d^2}\sum_{i\ne\ell}(A_{ij}-A_{\ell j})^2
    \frac{1-\mu_i^2}{N_i}.
\]

For equal coefficient-noise variances \(v\), this simplifies to \((2v/d)(1-A_{\ell j}/h)\). The worst multiplier relative to all \(d\) pairs is \(2(1+1/h)=13/6\) at \(h=12\). A conventional normalized Kronecker-Hadamard frame has one nonzero-sum row and 143 zero-sum rows, so its total constraint only repairs loss of the nonzero-sum row. The equal nonzero row sums of the cyclic construction are what make every individual mask repairable.

Two lost rows leave a nonzero invisible direction \(A_{\ell}-A_m\) of zero total. Adding or subtracting a sufficiently small multiple to a strictly positive profile leaves a valid profile with exactly the same retained observations. If several pairs are lost, a zero-filled estimate projects away their span. For \(q\) missing pairs, the omitted projection has diagonal \(q/d\) and every entry has magnitude at most \(q/d\) by positive semidefiniteness. The largest possible absolute bias of any specified pixel over nonnegative normalized profiles is exactly \(q/d\), attained by putting all mass on that pixel.

## Gain drift inside a pair

If the two gains differ, define their relative imbalance \(\delta_i=(g_i^+-g_i^-)/(g_i^++g_i^-)\). The conditional mean contrast becomes \((\mu_i+\delta_i)/(1+\mu_i\delta_i)\), with bias \(\delta_i(1-\mu_i^2)/(1+\mu_i\delta_i)\). In particular, \(|\delta_i|\le\epsilon<1\) bounds each contrast bias by \(\epsilon/(1-\epsilon)\). A coherent imbalance can carry through demultiplexing into a pixel bias of comparable size. A gain drift spec must therefore cover the two exposures within each pair.

## Reproducible synthetic check

Run `python -B check.py` in this directory with NumPy. It constructs the order-12 Paley input, checks all 144 exact integer matrix transforms and both Gram identities, and verifies noiseless photon-pair recovery in integer arithmetic for all 144 individual omissions. The code also checks a positive two-loss ambiguity example.

For 20,000 seeded trials with independent Poisson counts and an 8.3-fold range in mean detected totals, empirical pixel MSE was \(2.40625\times10^{-5}\) and the mean conditional prediction was \(2.40741\times10^{-5}\). For the same gradient profile at equal photon totals, the worst pixel-versus-rest variance was 1.98 times the frame variance. A deliberately coherent 2% within-pair imbalance biased one pixel by 0.0198 in normalized units. These are simulated observations under the specified photon model.
