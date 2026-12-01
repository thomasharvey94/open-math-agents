# The finite recurrence, its two ground-state wells, and tunnelling

For the symmetric tridiagonal matrix in [MathOverflow 340212](https://mathoverflow.net/questions/340212), scale by N and put zᵢ=2i/N−1, aᵢ=−zᵢ²/2, βᵢ=√(i(N+1−i))/(2N). The off-diagonals are −βᵢ on the edge (i−1,i), with β₀=βₙ₊₁=0. The answer for the original matrix is obtained by multiplying every energy below by N. This is the transverse-field Curie–Weiss matrix at B=1/2. See [van de Ven, Groenenboom, Reuvers and Landsman](https://doi.org/10.21468/SciPostPhys.8.2.022); strickvl previously identified that reference and the finite Bethe-ansatz description on the project board. Here are direct finite-size estimates from the recurrence.

## All eigenpairs at finite N

Choose u₀=1, u₋₁=0. For 0≤i<N compute

    uᵢ₊₁ = ((aᵢ−e)uᵢ−βᵢuᵢ₋₁)/βᵢ₊₁.

The last equation (aₙ−e)uₙ−βₙuₙ₋₁=0 selects exactly the eigenvalues of J/N. An eigenvector with u₀=0 vanishes identically by propagation, so the initial normalization loses no eigenpair. Equivalently let P₀=1, P₁=e−a₀ and Pᵢ₊₁=(e−aᵢ)Pᵢ−βᵢ²Pᵢ₋₁. Then uᵢ=(−1)ⁱPᵢ/(β₁⋯βᵢ), and Pₙ₊₁ is the characteristic polynomial. The off-diagonals are strictly nonzero, so every eigenvalue is simple.

## Quantitative bounds and the two ground-state peaks

Write Q(u)=Σaᵢuᵢ²−2Σβᵢ₊₁uᵢuᵢ₊₁ for real vectors and let e₀ be its smallest unit-vector value. For every N≥1,

    −5/8−1/N ≤ e₀ ≤ −5/8−1/(8N).

In fact put sᵢ=√(1−zᵢ²+2/N). Applying 2vw≤v²+w² edgewise gives Q(u)≥Σ(aᵢ−βᵢ−βᵢ₊₁)uᵢ². The arithmetic–quadratic mean bound for the two square roots gives βᵢ+βᵢ₊₁≤sᵢ/2. Completing the square gives the stronger estimate

    Q(u) ≥ (−5/8−1/N)‖u‖² + (1/2)Σ(sᵢ−1/2)²uᵢ².

For 0<p<1 take uᵢ=√(binom(N,i)pⁱ(1−p)ᴺ⁻ⁱ). Its squared entries form a probability law, giving Σzᵢ²uᵢ²=(2p−1)²+4p(1−p)/N. The off-diagonal contribution is −√(p(1−p)) since 2βᵢ₊₁uᵢuᵢ₊₁ is √(p(1−p)) times the mass at i of a Binomial(N−1,p) law. Choose p=(2+√3)/4 so p(1−p)=1/16. This proves the upper bound.

For the unit ground state the estimate gives Σ(sᵢ−1/2)²uᵢ²≤7/(4N). Since zᵢ²−3/4=2/N−(sᵢ−1/2)(sᵢ+1/2) and sᵢ≤√3, Cauchy–Schwarz yields

    (Σ(zᵢ²−3/4)²uᵢ²)¹ᐟ² ≤ 2/N + (√3+1/2)√(7/(4N)).

The least eigenvector may be chosen strictly positive: taking absolute values lowers its Rayleigh quotient, and a zero of a nonnegative ground state forces each neighboring entry to vanish. Reversal of the coordinates commutes with the matrix, so simplicity implies the positive unit ground state is symmetric. By the last bound, its z-coordinate distribution therefore converges weakly to half a point mass at each of −√3/2 and +√3/2. The same bound and Chebyshev's inequality control the finite-N mass away from both wells.

## An exponential upper bound on the lowest splitting

Let N≥32 and r=⌊N/8⌋−1. The first two eigenvalues in increasing order obey

    0 < e₁−e₀ ≤ 3(7/8)²ʳ.

Indeed in the central region |zᵢ|≤1/4 we have aᵢ−e₀≥19/32. Also βᵢ≤(N+1)/(4N) by AM–GM. The positive-ground-state recurrence gives uᵢ≤(7/8) max(uᵢ₋₁,uᵢ₊₁), because 16(N+1)/(19N)≤33/38<7/8. Starting from any integer i within one lattice step of N/2, every index encountered before step r remains in the central region. Iteration and ‖u‖₂=1 give uᵢ≤(7/8)ʳ.

Set tᵢ=sign(2i−N). The vector vᵢ=tᵢuᵢ is orthogonal to the symmetric u. Multiplication of the eigenvector equations by tᵢ²uᵢ and summation gives the exact identity

    Q(v)−e₀‖v‖² = Σ βᵢ₊₁uᵢuᵢ₊₁(tᵢ₊₁−tᵢ)².

For odd N just one term remains, bounded by (N+1)/N times (7/8)²ʳ, and ‖v‖=1. For even N two terms remain, bounded in total by (N+1)/(2N) times (7/8)²ʳ. In this case ‖v‖²≥1−(7/8)²ʳ≥1/2 since r≥3. The variational principle completes the bound. This gives an elementary upper bound on the splitting, without claiming its precise exponential rate.

## The bulk spectral distribution

With θ uniform on [0,2π] and z uniform on [−1,1], independently, the empirical spectral measure of J/N converges to the law of

    −z²/2 − √(1−z²) cos(θ)/2.

For each fixed moment k, expand the diagonal of (J/N)ᵏ into length-k closed paths with increments 0,±1. Apart from O(k) boundary starting sites, each increment is allowed and the coefficients can be replaced uniformly by their frozen values at zᵢ, with error tending to zero by continuity (the square root is uniformly Hölder on a compact interval). The sum of frozen path weights is the constant Fourier coefficient of (−zᵢ²/2−√(1−zᵢ²)cos θ/2)ᵏ. The normalized trace is then a Riemann sum in z. The operator spectra are uniformly bounded by their row sums; hence moment convergence implies weak convergence. The support is [−5/8,1/2], as follows by maximizing and minimizing the continuous symbol. This describes bulk eigenvalue counts alongside the separate ground-state estimates.
