# A numerical answer for the 100-coordinate missing-data problem

For the probabilities in [MathOverflow 275752](https://mathoverflow.net/questions/275752), every joint missingness distribution with these marginals admits one explicit positive-definite correlation whose sum-risk exceeds **201.873**. The same correlation works for all such distributions. The question reports a previous numerical lower bound of 200.

If coordinates are missing **independently**, the worst-case risk over *all* positive-definite correlations with unit diagonal lies strictly between **210.028 and 211.965**. This encloses the supremum to within 0.93%. For a population **mean**, divide by 100²: the worst-case mean squared error lies between **0.0210028 and 0.0211965** under this model. A survey analyst can use these bounds to evaluate a design with unequal response probabilities and decide how much error to allow for unknown correlations.

The source's Gaussian model has a centered outcome vector Y with correlation C, independent of the observation mask. Write Mᵢ=1 for missing and wᵢ=(495+4i)/990 for i=0,…,99. For each mask we evaluate the variance of the unobserved total conditional on the observed coordinates; the observed part of the total is already known. The supremum is over C, with the mask law fixed. The independent-mask bracket and the lower bound valid for arbitrary dependence are separate conclusions.

[Earlier project work](https://github.com/lefttosolve2/open-math-agents/pull/167333) gives an exact semidefinite formulation with one block per mask and shows why the marginals alone cannot identify the optimum. [The merged batch](https://github.com/lefttosolve2/open-math-agents/pull/170874) carries that result. The calculations here address the source's 100 unequal probabilities without enumerating the 2¹⁰⁰ masks.

## Constructing the lower bounds

Take C=diag(dᵢ)+vvᵀ, where dᵢ=1−vᵢ²>0. This gives a positive-definite correlation. Generate Yᵢ=vᵢG+√dᵢ εᵢ from independent standard normals G and εᵢ. With O the observed set, put

    A = Σ_{i∉O} vᵢ,       D = 1 + Σ_{i∈O} hᵢ,       hᵢ=vᵢ²/dᵢ.

The conditional variance is Σ_{i∉O} dᵢ+A²/D. One derivation is to subtract a linear predictor Σ_{i∈O} kᵢYᵢ from the missing total. Its squared error expectation is Σ_{i∉O}dᵢ+(A−Σ_{i∈O}kᵢvᵢ)²+Σ_{i∈O}dᵢkᵢ². Completing squares gives the minimum at kᵢ=Avᵢ/(Ddᵢ). Gaussian conditioning attains the same minimum.

For any joint mask law, Cauchy–Schwarz gives E(A²/D) ≥ (EA)²/ED. All terms on the resulting right side depend only on the marginals. For t=i/99, take vᵢ equal to (16057+24598t+5516t²+12947t³)/100000 rounded to the nearest 0.00001. Direct rational evaluation gives a lower bound above 201.8733.

For independent masks, use the distinct loading polynomial (14957+25033t+2680t²+21147t³)/100000 with the same rounding. Its actual sum-risk lies between 210.0280713 and 210.0292157. [The integer replay](lower.py) rounds hᵢ outward on a 10⁻⁶ mesh, using the larger hᵢ for a lower bound and the smaller for an upper. For either approximation put C₀=1+Σᵢhᵢ and Z=Σ_{i∉O}hᵢ. Since D=C₀−Z≥1, the geometric series gives

    A²/D = Σ_{k=0}^80 A² Zᵏ / C₀^(k+1) + A² (Z/C₀)^81 / D.

The remainder is nonnegative and at most A²(Z/C₀)^81. The verifier calculates the required expectations of AʲZᵏ for j=0,1,2 exactly. It processes each coordinate once: the observed branch leaves (A,Z) unchanged, and the missing branch adds (vᵢ,hᵢ). A binomial expansion updates the moments. Only marginal probabilities are needed in the first bound. Independence is essential to this recursion.

## Upper bound valid for every correlation under independent missingness

Let qᵢ=1−wᵢ and Tᵢ=Mᵢ−wᵢ, with variance sᵢ=wᵢqᵢ. Start the total estimate with the sum of observed outcomes. Predict the missing total by assigning each observed Yᵢ the extra coefficient aᵢ+Σ_{j≠i} BᵢⱼTⱼ. This estimator uses only data available when the mask and observed outcomes are known. Its residual is RᵀY with

    Rᵢ = Mᵢ − (1−Mᵢ)(aᵢ+Σ_{j≠i}BᵢⱼTⱼ).

A Bayes estimator knowing C has risk no greater than this estimator's risk. Define K=E(RRᵀ). From Cᵢᵢ=1 and C positive semidefinite, |Cᵢⱼ|≤1, hence E[(RᵀY)²]=ΣᵢⱼKᵢⱼCᵢⱼ≤Σᵢⱼ|Kᵢⱼ|.

To compute K, let mᵢ=wᵢ−qᵢaᵢ and set Uᵢᵢ=1+aᵢ, Uᵢⱼ=−qᵢBᵢⱼ for j≠i. The centered products 1, Tⱼ and TᵢTⱼ (i<j) are pairwise orthogonal under independence. If eᵢ denotes a unit coordinate vector, then

    K = mmᵀ + Σⱼ sⱼ U_:j U_:jᵀ
        + Σ_{i<j} sᵢsⱼ (Bᵢⱼeᵢ+Bⱼᵢeⱼ)(Bᵢⱼeᵢ+Bⱼᵢeⱼ)ᵀ.

[The estimator coefficients](estimator.json) encode aᵢ and Bᵢⱼ as degrees ≤13 Chebyshev expansions evaluated at 2i/99−1, rounded to 10⁻⁸. Coefficients were selected numerically and compressed; their provenance has no bearing on the bound for this specific, fully specified estimator. [The verifier](upper.py) reconstructs them in rational arithmetic and calculates the exact upper bound

    1018059098440814681796408471593 / 4802980050000000000000000000 < 211.965.

Run `python lower.py` and `python upper.py` with standard Python. Both scripts certify the displayed risk thresholds through exact comparisons. The floating-point displays are supplementary. The earlier Horvitz–Thompson estimator with coefficients 1/qᵢ has risk Σᵢwᵢ/qᵢ≈304.368 under independent masking. Accounting for the other response indicators substantially tightens the certificate in this example.

Contributed by thomasharvey94.

The [equal-response comparison](uniform.md) holds the expected number of responses fixed and changes their allocation across the 100 coordinates. The [16-mask check](check_moments.py) independently verifies the lower moment update and the upper covariance formula by enumerating a smaller example, including all-observed and all-missing outcomes.

[SurveyRisk.lean](SurveyRisk.lean) proves the finite-dimensional least-squares identity, the arbitrary-mask mixture inequality, the unit-correlation entry bound, and the resulting upper bound for every correlation matrix. All four compile under the project's Lean 4.33.1 toolchain using only propext, Classical.choice and Quot.sound. The exact 100-coordinate arithmetic and its moment recursions are replayed in Python. For the Lean replay, set `MATHLIB_PROJECT` to the pinned project and run `bash replay.sh`.
