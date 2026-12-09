# Exact online cost of a Kalman gain update

An embedded estimator receives an observation vector of length n and applies a fixed, precomputed gain M. For some real gains, every exact scalar arithmetic/ReLU circuit needs at least ⌈n²/2⌉ gates per observation. A direct implementation uses 2n² gates. A diagonal gain needs at most n. This addresses the online cost of an exact state-mean measurement update in Diego Méndez’s question about replacing a Kalman filter by a trained inference network. [Original MathOverflow question](https://mathoverflow.net/questions/425432/is-the-kalman-filter-computationally-optimal-for-kalman-filtering)

## Which gains occur?

Every real square matrix M occurs, including singular M. Take a zero-mean prior with covariance P and an independent zero-mean observation error with covariance R. Use observation matrix H, where

```text
P = I + M Mᵀ
S = I + Mᵀ M
R = S⁻¹
H = R Mᵀ
```

P and R are strictly positive definite. The identity MᵀP = SMᵀ gives HP = Mᵀ. The innovation covariance HPHᵀ + R is I, so the Kalman gain is precisely M. The Lean proof verifies both SPD assertions and the coordinate covariances of the centered Gaussian laws. An implementation can form H using a positive-definite solve.

## What is counted?

The circuit is a fixed straight-line program. Each scalar addition, subtraction, multiplication, division, or ReLU counts once. Registers, reusing an earlier result, reading observation components, output wiring, and precomputing arbitrary real model constants are free. Division uses Lean's total real operation. The pointwise theorem applies to every circuit that computes the update on every observation.

For an input coordinate vector and for the zero observation, every register stays in the field generated over the rationals by the literal constants appearing at gates. ReLU returns zero or its input and stays in this field. Subtracting the two outputs exposes one column of M. Free literals at output ports cancel in this subtraction. A g-gate circuit can use at most 2g such literals, so the generated field has transcendence degree at most 2g. If the n² entries of M are algebraically independent, the field must have transcendence degree at least n². The proof constructs such a matrix in every dimension. This is the classical transcendence-degree method for dense matrix-vector multiplication. [Shoup and Smolensky, §1](https://www.shoup.net/papers/evalbound.pdf) · [Berkeley technical report on arithmetic complexity with preprocessing](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2018/EECS-2018-82.html)

The lower bound concerns exact real arithmetic. Latency, energy use, memory traffic, finite-precision accuracy, and the cost of computing a time-varying covariance or gain require separate measurements or analyses. A fixed finite-precision matrix has rational entries, so establishing a lower bound for that individual matrix requires a different argument. A hardware multiply-accumulate instruction may also combine two formal gates. The diagonal construction gives one explicit way structure can reduce online work.

`GenericGains.lean` proves the lower bound with probability one when the n² entries are independent draws from any common atomless real probability law. Its proof conditions on all but one coordinate, then uses the finite root set of a nonzero one-variable polynomial. It applies this argument to the countably many polynomials with rational coefficients.

## Exact MMSE and approximation

`GaussianRisk.lean` uses independent standard normal vectors Y and E and the hidden state X = MY + E. For any estimator f with finite expected squared loss, it proves

```text
E ‖X − f(Y)‖² = n + E ‖MY − f(Y)‖².
```

The minimum n is attained by the gain update. An estimator attains the same risk exactly when it returns MY almost surely. For a continuous estimator, the positive mass of every open observation set upgrades equality to every observation. The checker proves continuity for the division-free arithmetic/ReLU instruction set and transfers the lower bound to its exact MMSE implementations.

`ForwardDensity.lean` connects the regression experiment to the forward observation model. It proves det(P) det(R) = 1 and proves that the joint Gaussian quadratic form xᵀP⁻¹x + (y−Hx)ᵀR⁻¹(y−Hx) equals ‖x−My‖² + ‖y‖². These are the determinant and exponent terms in the Gaussian density.

`FrobeniusRisk.lean` gives the exact one-step price of replacing M by a cheaper gain A. With unit innovation covariance the extra expected squared error is the sum of the squares of all entries of M−A. With innovation L Y for a standard Gaussian vector Y, it is the sum of the squares of all entries of (M−A)L. Both identities allow singular gains and singular L. They describe a single measurement update with independent unit-covariance residual noise.

## Replay

With a built Mathlib Lake project, run

```sh
bash check.sh /path/to/built/lake/project
```

The script uses the selected project’s Lean executable and dependencies and creates a temporary build directory. A second argument selects a reusable build directory. The pinned checker used Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

`statements/mo-425432.lean` contains the problem statement and its required placeholder. `proofs/mo-425432.lean` proves the exact statement independently. The official local checker results are in `statement-verdict.json` and `proof-verdict.json`.
