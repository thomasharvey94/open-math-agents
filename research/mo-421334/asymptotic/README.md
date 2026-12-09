# An analytic sign formula for each prolate eigenvalue on fine grids

For each fixed integer j > 1 there exists n₀(j) > j such that the largest eigenvalue of M₂ strictly exceeds that of M₁ and every other ordered eigenvalue is strictly smaller, simultaneously for all n ≥ n₀(j). The leading coefficient is explicit for every continuous-band taper. This gives a fine-grid sampling-error formula without numerical verification of individual signs. [Original MathOverflow question](https://mathoverflow.net/questions/421334/eigenvalues-of-two-positive-definite-toeplitz-matrices)

On the Left to Solve board, **mwbimh** previously supplied a written argument for all j,n, using validated coefficients for the first sixteen spectral positions and an exterior-power argument beyond them. Their notes also give the midpoint representation, the matrix of the first variation, perturbation bounds and executable certificates. The argument below explains the sign of that variation by a single Jacobi identity. It neither establishes a uniform grid threshold nor independently verifies their general finite-grid proof. [Project discussion, notes 934610–934676](https://lefttosolve.com/p/mo-421334)

## Matrices and classical spectral facts

Write D = 2ʲ, N = 2ⁿ, θ = π/D. Use indices 0 ≤ i,l < D. For d = i−l, the entries of A = M₁ and B = M₂ are sin(θd)/(πd) and sin(θd)/(N sin(πd/N)), with common diagonal 1/D. Write eigenvalues in descending order.

Slepian’s discrete prolate matrix with parameters D and W = 1/(2D) is A. Its eigenvalues are positive and simple. Its real normalized eigenvectors vₖ also diagonalize the real symmetric Jacobi matrix

```text
tᵢ = i − (D−1)/2,       L = (D²−1)/4,       aᵢ = i(D−i)/2
Tᵢᵢ = tᵢ² cos θ,         Tᵢ,ᵢ₋₁ = aᵢ,          Tᵢ,ᵢ₊₁ = aᵢ₊₁ .
```

In his §II, (7)–(8) give simplicity, (18)–(21) identify the Toeplitz matrix, and (14)–(16), (25)–(26) give the Jacobi recurrence, differential equation and centered Fourier series. His angular variable is 2πf. At this bandwidth every entry of A is positive, so its leading eigenvector is strictly positive. Commutation and simplicity make this vector an eigenvector of T. Only the largest eigenvalue of T has a strictly positive eigenvector, by Perron–Frobenius after adding a scalar identity if necessary. Thus the leading modes match; the proof below needs no further correspondence of their orderings. [Slepian, Bell System Technical Journal 57 (1978), 1371–1430](https://doi.org/10.1002/j.1538-7305.1978.tb02104.x) · [Original issue, pp. 1374–1380](https://bitsavers.computerhistory.org/magazines/Bell_System_Technical_Journal/BSTJ_V57N05_197805.pdf#page=146)

## Exactly one positive Jacobi shift

Set K = T − L cos θ I. At the two endpoints a₀ = aᴅ = 0, so ghost values are harmless. From aᵢ + aᵢ₊₁ = L − tᵢ² and aᵢ − aᵢ₊₁ = tᵢ, the cosine and sine addition formulas give

```text
[K cos(tθ)]ᵢ =  tᵢ sin θ sin(tᵢθ),
[K sin(tθ)]ᵢ = −tᵢ sin θ cos(tᵢθ).
```

Since D is even, 0 < |tᵢ|θ < π/2. The cosine trial vector and its image under K are strictly positive. Taking the scalar product with a strictly positive leading eigenvector proves that the largest eigenvalue of K is positive.

Restrict odd reflection to the right half of the grid, tᵢ > 0. The restricted sine trial vector is strictly positive and its image strictly negative. The odd Jacobi block K₋ has positive interior off-diagonals, hence a positive leading eigenvector. Pairing with it proves that the largest eigenvalue of K₋ is strictly negative. On the same half-grid, the even block is K₊ = K₋ + 2aᴅ╱₂ eeᵀ, where e is the coordinate adjacent to the reflection boundary. Both blocks have the same quadratic form on e⊥, so min–max bounds the second eigenvalue of K₊ above by the largest eigenvalue of K₋. Their spectra together comprise the spectrum of K. Consequently, if Tvₖ = χₖvₖ, then χₖ − L cos θ is positive for the leading concentration mode and strictly negative for every other one.

## The finite-sum identity

At fixed D the expansion z/sin z = 1 + z²/6 + O(z⁴), evaluated at z = πd/N, gives B = A + N⁻² H + Oᴅ(N⁻⁴) in operator norm. With zero diagonal, the variation is

```text
Hᵢₗ = Aᵢₗ π²d²/6 = (π/6)(tᵢ−tₗ) sin((tᵢ−tₗ)θ).
```

For a normalized real common eigenvector v with Jacobi eigenvalue χ define

```text
C = Σᵢ vᵢ cos(tᵢθ),       S = Σᵢ vᵢ sin(tᵢθ),
X = Σᵢ tᵢvᵢ sin(tᵢθ),     Y = Σᵢ tᵢvᵢ cos(tᵢθ).
```

Expanding sin((tᵢ−tₗ)θ) in the double sum and exchanging i,l gives vᵀHv = (π/3)(CX−SY). Symmetric pairing of the two Jacobi trial identities against v gives sin θ X = (χ − L cos θ)C and −sin θ Y = (χ − L cos θ)S. Hence

```text
3 sin θ · vᵀHv = π (χ − L cos θ) (C²+S²).
```

The endpoint energy C²+S² is strictly positive. To see this, put F(ω) = Σᵢ vᵢ exp(i tᵢω). The Jacobi recurrence, with its zero end weights, gives Slepian’s differential equation (16),

```text
χF = (cos ω − cos θ) F″ − sin ω F′ + L cos ω F.
```

The finite exponential polynomial F is entire and nonzero as a function. If F vanished at θ with first nonzero Taylor term c(ω−θ)ᵐ, m ≥ 1, the coefficient of (ω−θ)ᵐ⁻¹ would give −c m² sin θ = 0. Thus F(θ) = C+iS is nonzero. Slepian likewise proves nonvanishing at both endpoints in §IV, after (115). The endpoint relation F′(θ) = (L cos θ − χ) F(θ)/sin θ gives an alternative derivation using the composite midpoint error for |F|² on [−θ,θ]. [Primary source](https://doi.org/10.1002/j.1538-7305.1978.tb02104.x)

## Ordered eigenvalues

The entries of B extend real-analytically to s = N⁻² near s = 0 by the even Taylor series for z/sin z. Since the eigenvalues of A are simple, the implicit function theorem applied to its characteristic polynomial gives analytic eigenvalue branches. A nonzero column of the adjugate at each simple eigenvalue gives a local analytic eigenvector after normalization. The finite positive gaps preserve the sorted order for sufficiently small s. Differentiating the normalized eigenvector equation at zero gives λ′ₖ(0) = vₖᵀHvₖ. Therefore

```text
λₖ(B) − λₖ(A) = [π/(3N²)] (χₖ − L cos θ) |Fₖ(θ)|² / sin θ + Oᴅ(N⁻⁴).
```

Each coefficient has the required strict sign. A maximum of the finitely many thresholds works for all k at fixed D. This conclusion does not bound the finite set j < n < n₀(j) by itself. For applications it quantifies, mode by mode, the bias in maximal spectral concentration measured on the discrete frequency grid.

## A computable sufficient grid size

For the original dyadic matrices let γₖ be the coefficient of N⁻² in the formula above, and let gₖ be the distance from λₖ(A) to the nearest other eigenvalue of A. Define q = π²(D−1)², U = 13q/60 and R = q²/20. A sufficient condition for the strict comparison at index k is

```text
N² > max(q, 4U/gₖ, (R + 2U²/gₖ)/|γₖ|).
```

Indeed, let s = N⁻². For |z| ≤ 1 the alternating sine series gives sin(z)/z ≥ 5/6 and |sin(z)/z − 1 + z²/6| ≤ z⁴/120. Writing 1/u = 1+(1−u)+(1−u)²/u gives |z/sin z−1−z²/6| ≤ z⁴/20. As |Aᵢₗ| ≤ 1/D, a maximum row-sum bound yields ‖H‖ ≤ q/6 and ‖B−A−sH‖ ≤ s²R. For sq ≤ 1, e = ‖B−A‖ ≤ sU.

Write B in the orthogonal decomposition into vₖ and its orthogonal complement. The complementary block is within e of the corresponding block of A. The kth eigenvalue of B lies within e of λₖ(A) by Weyl’s inequality. It is therefore separated from the spectrum of that complementary block by at least gₖ−2e. If e ≤ gₖ/4, the scalar Schur complement bounds the difference between λₖ(B) and its diagonal entry vₖᵀBvₖ by 2e²/gₖ. Consequently,

```text
|λₖ(B) − λₖ(A) − sγₖ| ≤ s²(R + 2U²/gₖ).
```

The displayed threshold makes this remainder smaller than s|γₖ|. Rigorous application with numerically computed DPSS data uses certified lower bounds on gₖ and |γₖ|. The bound can be conservative for tiny spectral gaps. The perturbation strategy and large-grid certificates also appear in mwbimh’s board note 934676. [Project discussion](https://lefttosolve.com/p/mo-421334)

## Other record lengths and bandwidths

The same result holds for **every integer D ≥ 2** and **every 0 < θ < π/(D−1)**. Let m denote any positive integer number of midpoint cells over the band. The full-band Gram matrix has diagonal θ/π and off-diagonal sin(dθ)/(πd); the midpoint version multiplies each entry by (dθ/m)/sin(dθ/m), interpreted by continuity whenever necessary. For fixed D and θ, its kth ordered eigenvalue differs from the integral version by

```text
[θ²/(3πm²)] (χₖ − L cos θ) |Fₖ(θ)|² / sin θ + O(m⁻⁴).
```

The bandwidth condition keeps the Toeplitz entries positive and every cosine trial coordinate positive. Even D uses the proof above. For odd D, the center has t = 0, where the cosine image is zero; all other coordinates remain strictly positive. The odd vectors vanish at the center. In orthonormal reflection coordinates, deleting the center from the even block leaves precisely the odd block, so principal-submatrix interlacing gives the same strict split. The case D = 2 has one-dimensional even and odd blocks and needs no second eigenvalue in the even block.

Thus doubling the number of frequency cells reduces the leading bias of each fixed mode by a factor of four. The extrapolation (4λₖ(2m)−λₖ(m))/3 has error O(m⁻⁴) for fixed D and θ. These are asymptotic estimates. A rigorous finite-grid tolerance requires a bound on the remainder and a gap estimate.

## Sharp bandwidth cutoff for the signs of the leading bias

For any 0 < θ < π, let W be the θ-independent weighted path adjacency with off-diagonals aᵢ, and G its diagonal matrix of positive degrees gᵢ = aᵢ+aᵢ₊₁ = L−tᵢ². Then K = W−cos θ G. Congruence by G⁻¹ᐟ² shows that the signs of its eigenvalues, counted with multiplicity, are the signs of ρₗ−cos θ, where ρₗ are the decreasing eigenvalues of the single θ-independent normalized adjacency G⁻¹ᐟ²WG⁻¹ᐟ². This path matrix is irreducible with nonzero off-diagonals and has simple spectrum. Its largest eigenvalue is 1, with positive eigenvector having entries √gᵢ.

Consequently, **exactly one first-order bias coefficient is positive and the other D−1 are strictly negative precisely when 0 < θ < arccos ρ₂**, where ρ₂ denotes the second-largest eigenvalue. Every successive threshold arccos ρₗ changes the number of positive coefficients by one. At a threshold one coefficient vanishes, so its finite-grid sign requires higher-order analysis. Slepian’s common eigenvalue ordering identifies which spectral positions these counts refer to. The replay gives thresholds of approximately 1.380971 π/D for D=9 and 1.375535 π/D for D=12. This criterion concerns leading sampling bias for fine grids; it makes no monotonicity assertion for arbitrary finite grid sizes.

## Finite-dimensional checks of the classical spectral inputs

Here is an alternative to using Slepian’s differential equation for endpoint nonvanishing. Write Eᵢ = exp(iθtᵢ) and evaluate a polynomial p at the centered locations. Then K(Ep)ᵢ = Eᵢ q(tᵢ), where

```text
q(t) = exp(−iθ)(L−t²+t)p(t−1)/2
     + exp( iθ)(L−t²−t)p(t+1)/2
     + (t²−L)cos θ p(t).
```

For a monic polynomial of degree r, the terms of degree r+2 cancel. The coefficient of degree r+1 is −i(r+1)sin θ, including when r = 0. Therefore E, KE, …, Kᴰ⁻¹E have respective polynomial degrees 0,…,D−1 after removing the nonzero coordinate factors Eᵢ. These vectors form a basis by the Vandermonde determinant. A real Jacobi eigenvector v with vᵀE = 0 would satisfy vᵀKʳE = 0 for every r by symmetry, contradicting this basis. This proves F(θ) ≠ 0 by finite-dimensional algebra.

For a direct simplicity check, the difference TA−AT at entry (i,l) is (tᵢ+tₗ)/2 times

```text
2d cos θ A(d) − (d−1)A(d−1) − (d+1)A(d+1).
```

This vanishes by the sine addition formula because d A(d) = sin(dθ)/π holds even at d = 0. The irreducible Jacobi matrix T has simple eigenvalues: its first row and the recurrence determine a whole eigenvector from its first nonzero endpoint coordinate. Its real eigenvectors have even or odd reflection parity since T commutes with reflection. They form a common eigenbasis with A.

Set X = diag(t), cᵢ = cos(tᵢθ), sᵢ = sin(tᵢθ), and define [U,V] = UV−VU. The entry formulas give [X,A] = (scᵀ−csᵀ)/π and A′(θ) = (ccᵀ+ssᵀ)/π. Suppose two distinct Jacobi eigenvectors u and v share a concentration eigenvalue. Opposite parities would give uᵀ[X,A]v = 0 by that common eigenvalue, although the rank-two formula makes it a nonzero product: each even eigenvector has a nonzero cosine coefficient at θ, and each odd one a nonzero sine coefficient. For equal parities differentiate [T,A] = 0 to get [T,A′] = −[T′,A]. The right side again has zero u,v matrix element, while the left gives (χᵤ−χᵥ)uᵀA′v ≠ 0. This proves simplicity independently of the classical reference. The differentiation is of the matrices at fixed indices and requires no differentiability of eigenvectors.

## Replay and scope

From this directory, run

```sh
bash check.sh /path/to/built/lake/project
python verify_slopes.py
```

The Lean module `FirstVariation.lean` proves the trigonometric identities, strict trial signs, expansion of the quadratic form, and symmetric eigenvector pairing. `Jacobi.lean` implements the full finite shifted matrix, including its endpoint rows, and proves the formula for each of its real eigenvectors. These are kernel-checked algebraic results. The Perron and interlacing argument, nonvanishing and simplicity, norm estimates and analytic eigenvalue perturbation are given in prose. The pinned test uses Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. An optional second argument selects a reusable Lean output directory.

The independent numerical check uses Python and mpmath 1.3.0 at 85 decimal digits, on D = 9 with θ = π/12 and D = 12 with θ = π/18. It compares the predicted leading bias to the actual sorted eigenvalue shifts at 63, 127 and 255 midpoint cells. Across all modes, the maximum relative discrepancy decreases from 2.00% to 0.123% in the first case, and from 5.21% to 0.327% in the second. These computations illustrate the asymptotic rate; the mathematical proof supplies the sign.
