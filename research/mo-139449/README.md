# Which boundary measurements determine light transport through a slab?

An optical engineer may know the illumination entering each face of a slab and want the intensity leaving it. The direction cosine μ changes sign, so positive directions enter at the left face and negative directions enter at the right. Prescribing all directions at the left face, as in the source question's initial-value formulation, is a different experiment. The source equation is the unit-absorption, unit-angular-diffusion case of the model below. [Original question](https://mathoverflow.net/questions/139449)

```text
μ ∂z f − η ∂μ[(1−μ²) ∂μ f] + σ f = q,      −1 ≤ μ ≤ 1,   0 ≤ z ≤ 1.
```

For bounded angular derivatives, the flux coefficient vanishes at μ = ±1. At μ = 0 a smooth solution must satisfy η fμμ − σ f + q = 0. In particular, a nonzero constant initial angular profile fails this compatibility condition for the homogeneous source equation. Even on grids that omit zero, prescribing all directions at one face produces growing modes. For an even angular count m, let A be the positive definite discrete absorption and diffusion operator and U the diagonal matrix of direction cosines. Write A = C Cᵀ. The spatial generator −U⁻¹ A is similar to the symmetric matrix −Cᵀ U⁻¹ C. Inertia gives exactly m/2 growing modes. The Rayleigh quotient at C⁻¹e for the nearest negative ordinate is at least σm since A ≥ σI. For σ = η = 1 the largest growth rate increases from 250.4 at eight angles to 16,360 at 32. Perturbations in the corresponding eigenmode are amplified by exp(rate) across unit thickness. This calculation concerns the angular discretization.

## Computing with illumination on both faces

Use cell centers in space and angle, conservative centered angular fluxes and upwind streaming. For angle cell j numbered from zero, the left-face coupling is ηj(m−j). All off-diagonal entries are nonpositive. Each row's diagonal exceeds the sum of the absolute off-diagonals by σ in the interior, and by σ + |μ|/Δz on an incoming boundary row. The discrete maximum principle proves positivity and uniqueness. If r is the residual of an approximate grid solution, its maximum intensity error is bounded by the maximum of |r| divided by the corresponding row margin. This permits an independent integer check of a floating-point calculation.

The implementation factors two tridiagonal angular blocks once. A forward positive-angle sweep and backward negative-angle sweep leave one interface unknown per spatial cell. GMRES solves this reduced system. A plain fixed-point iteration and a separately assembled full sparse solve provide cross-checks. For odd angular counts the zero ordinate participates in the angular balance with zero streaming.

For a smooth continuum solution, write M for suprema of the indicated derivatives on the closed slab. Taylor expansion of the two angular flux terms, including the collapsed outer face, bounds angular truncation error by Δμ²(Mμμ/4 + Mμμμ/3 + Mμμμμ/12). Interior upwinding contributes at most Δz Mzz/2. Supplying an incoming face value half a cell from the center adds at most |μ| Mz/2 to that row's residual. Dividing by the actual row margin gives the following sufficient maximum error bound on cell centers.

```text
[Δz Mzz/2 + η Δμ² (Mμμ/4 + Mμμμ/3 + Mμμμμ/12)] / σ + Δz Mz/2
```

The manufactured field (1+z+z²)(1+μ+μ²) tests this bound on grids that include grazing. Its maximum absolute error fell from 0.0811 on 16 space cells to 0.0115 on 128. Sharp changes near grazing can violate these smoothness assumptions.

## Published optical benchmark

Ganapol and López Pouso give four outgoing intensities at the right face for thickness one, σ = 0.02, η = 0.01, and incoming intensities 1 and 2. Their Table 1 gives **1.166710, 0.9937393, 0.9678584 and 0.9747933** at μ = 0.2, 0.4, 0.6 and 0.8 using 1,600 angular directions. The 512 × 512 calculation here agreed within **0.0000161** at those four directions using linear angular interpolation and the last cell's outgoing trace. It took 30 interface iterations for 262,144 cell intensities. The integrated balance defect was below 3 × 10⁻¹⁴. Comparison with four published values is an empirical accuracy check. The exact residual certificates below concern the discrete equations. [Published benchmark, equations 1 and Table 1](https://doi.org/10.15406/paij.2023.07.00305)

| Exact residual replay | Outgoing integrated flux, both faces | Certified maximum intensity error |
|---|---:|---:|
| Original coefficients, left incidence 1, right incidence 0, 24 × 25 grid | 0.137183649 | < 2.60 × 10⁻¹⁰ |
| Published coefficients and incidence, 32 × 32 grid | 1.442115165 | < 1.46 × 10⁻⁹ |

From this directory run `python benchmark/check_witness.py` with standard Python to verify the stored grids. With NumPy and SciPy installed, `python benchmark/slab.py` runs the refinement study, `python benchmark/validation.py` checks the manufactured data, independent solves, reflection symmetry and maximum principle, and `python benchmark/initial_value.py` reproduces the spatial growth calculation. The validation script regenerates the two grid witnesses.
