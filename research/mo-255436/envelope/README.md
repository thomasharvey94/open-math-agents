# Choosing a sensor's clipping limit

Suppose the two unclipped channels have centered Gaussian marginals with standard deviations σ₁ and σ₂. Their dependence may be arbitrary. Each instrument clips at its own symmetric limit t₁ or t₂. The raw covariance is α and the clipped covariance is c. The clipped means are zero by marginal symmetry.

## A sharp guarantee across all dependence patterns

Let a be the smaller of t₁/σ₁ and t₂/σ₂, and b the larger. For positive scales the largest possible absolute error is

\[
\sup |\alpha-c|=2\sigma_1\sigma_2\{Q(a)+a[\phi(b)-bQ(b)]\},
\]

where Q and φ are the standard normal upper tail and density. If either scale is zero, the error is zero. The bound permits separate gains and clip levels. It applies when a raw covariance is supplied as well, although its extrema over *all* couplings need not both be attainable at that particular covariance. [Threshold calculator](envelope.py)

For limits set to the same multiple of each channel's own standard deviation, the following settings use the full allowed error budget. Round **up** when configuring a limit.

| Maximum absolute covariance error as a fraction of σ₁σ₂ | Minimum common limit, rounded up |
|---:|---:|
| 10% | 1.89744σ |
| 5% | 2.19440σ |
| 1% | 2.77870σ |
| 0.1% | 3.46386σ |

To see why the bound is sharp, write f and g for the two clips. For ordered pairs x₁≤x₂ and y₁≤y₂, swapping the crossing pairing to the ordered one increases the summed product distortion by (x₂−x₁)(y₂−y₁)−(f(x₂)−f(x₁))(g(y₂)−g(y₁)). This is nonnegative because both clips are nondecreasing and 1-Lipschitz. The rearrangement bound puts the maximum on common quantiles and the minimum on opposite quantiles. Equivalently, bound the magnitude products using the upper Fréchet bound for two monotone functions. Symmetry gives the matching extrema by taking (X,Y) = (σ₁Z,±σ₂Z). For Z≥0 the integrand divided by σ₁σ₂ is zero up to a, z²−az from a to b, and z²−ab beyond b. Integrating against the half-normal density gives the displayed expression. The Lean development supplies an independent integrated inequality. [Supermodular rearrangement bounds](https://doi.org/10.1080/03610918.2013.791368) · [Sharp matrix-free probability bound](../sharpformal/UnequalClipping.lean)

## What a known raw covariance tells you

Take standard normal marginals and clip both at one standard deviation. Even if the raw covariance is zero, the clipped covariance can be **above 0.28** or **below −0.28**. Independence gives zero. A simple explicit example sets Y=Z for |Z|≤b and Y=−Z outside; choose b so the two regions carry equal second moment. The marginal law is unchanged. At b≈1.53817225 the raw covariance is zero and the clipped covariance is approximately 0.26804554. The finite transport calculation improves the attainable magnitude to at least 0.28142900. [Explicit example](envelope.py) · [Verified finite transport bounds](correlation-intervals.json)

| Raw correlation | Smallest possible clipped covariance | Largest possible clipped covariance |
|---:|---:|---:|
| 0 | [−0.29328717, −0.28142900] | [0.28142900, 0.29328717] |
| 0.5 | [0.01605855, 0.02489777] | [0.45409913, 0.46121262] |
| 0.9 | 0.41605855096… | 0.51605855096… |

Each bracket encloses an extremum over all couplings with the specified marginals and raw correlation. Mixtures of couplings fill the interval between the actual minimum and maximum. At 0.9 the two endpoints follow exactly from the formulas in the next paragraph. The last displayed digits there are rounded.

Write C=E[clip(Z,1)²] and A=E[Z² 1{|Z|≤1}]. The lower endpoint equals ρ−(1−C) for every ρ≥1−2A≈0.602504. Keep the tails fixed and mix keeping and negating the central measurements. This varies raw covariance continuously without changing the full distortion 1−C. For the upper endpoint keep the central sample fixed and preserve the sign of each tail sample. Divide the conditional upper-tail magnitudes into four equal-probability bins, then pair bins in reverse order and sample independently within the paired bins. This yields identical clipped values and raw correlation in [0.8913073499, 0.8913073500]. Mixing with the identical pair gives c=C at every higher correlation. Cauchy–Schwarz gives c≤C. [Interval arithmetic and attainment check](plateau.py)

If the two measurements are **jointly Gaussian**, fewer couplings are possible. At ρ=0.5 the clipped covariance lies in [0.238169165800, 0.238169165801]. The calculation uses the classical Gaussian Hermite expansion. For an odd degree k, the unnormalized coefficient is P(|Z|≤t) at k=1 and −2φ(t)Heₖ₋₂(t) thereafter. Integration by parts gives these coefficients. Mehler's identity multiplies matching coefficients by ρᵏ/k!, and Cauchy–Schwarz bounds the remainder by the unused coefficient energies times |ρ| to the first omitted degree. [Verified series](joint_normal.py) · [Voigtlaender's analysis of the same clipping problem](https://doi.org/10.1007/s10959-020-01017-w)

## Replaying an instrument calibration

NIST's *Norris* reference dataset contains 36 observed calibration pairs for ozone monitors. Center the two columns at their separate sample means and impose a **hypothetical symmetric limit of 400** in the original data units. With divisor 36 the raw covariance is 117,971.224506 and clipping removes 22,931.580905, about **19.44%**. The clipped columns are recentered for the covariance calculation. This replay makes no Gaussian assumption about NIST's calibration levels, which were chosen for a regression study. It does not imply that an actual monitor saturated during the study. [Original NIST observations](https://www.itl.nist.gov/div898/strd/lls/data/LINKS/DATA/Norris.dat) · [Exact-arithmetic replay](envelope.py)

When only the two finite marginal samples are retained, sorted and reverse-sorted pairing give the sharp covariance-loss bounds by the same swap calculation. The correction for nonzero clipped means is the same for every pairing. At limit 400 the open-data sample allows losses from −20,011.025975 to 22,931.585627. Its actual pairing is within 0.005 squared units of the largest possible loss. This establishes an upper bound for those observed marginals. It does not assume future readings follow that empirical distribution.

## The fixed-correlation certificate

Represent each input by its half-normal magnitude and a sign. Given any joint law of magnitudes and a sign-product S, an independent fair common sign restores both centered Gaussian marginals. The two moments to track are E[SUV] and E[Sf(U)g(V)]. A correlation constraint fixes the first. For any scalar λ, an upper bound on E[|f(U)g(V)−λUV|] plus λρ bounds the second.

Each marginal is split into equal-probability quantile bins. The verifier encloses their conditional means and the means after clipping. For rounded bin values U₀,V₀,F₀,G₀, the clipped-product approximation error is at most ‖f(U)−F₀‖₂‖g(V)‖₂ + ‖F₀‖₂‖g(V)−G₀‖₂. The corresponding raw error is multiplied by |λ|. The remaining finite cost matrix has uniform marginals. Integer row and column potentials that dominate every absolute cost give a valid upper bound after averaging. The verifier checks these inequalities entry by entry. A permutation and signs give an actual coupling by drawing the two truncated magnitudes independently within their assigned bins. Mixing two such couplings on opposite sides of the requested correlation gives a feasible lower bound at exactly that correlation. Reflecting Y gives the bound for the minimum.

SciPy proposes quantiles and assignments. Each quantile is checked using integral bounds, and the assignment dual uses checked integer inequalities. The fixed-point arithmetic rounds outwards, encloses π by Machin's formula, and controls the normal density and integral series by their alternating remainders. The reported table uses 512 bins and up to 13 tested slopes. [Transport verifier](transport.py) · [Interval operations](intervals.py) · [Tests against independent calculations](test_transport.py) · [Related work on constrained dependence](https://doi.org/10.1137/21M144709X)

```sh
python envelope.py
python transport.py --bins 512 --rho 0 .5 .9
python plateau.py
python joint_normal.py
python -m unittest discover -s .
```
