# A rigorous 37-qubit permutation-invariant code correcting three errors

Problem: `minimum-symmetric-qubit-code-three-errors` (Left to Solve physics; Bond, Minář, Ozols,
Safavi-Naini, Visnevskyi, Conjecture 3.1, case t = 3).

## Result

**Theorem (computer-assisted, exact arithmetic).** There is an admissible code in the brief's sense
at n = 37: two orthonormal, fully permutation-invariant vectors c0, c1 in (C^2)^{⊗37} with
⟨c_a, P c_b⟩ = λ_P δ_ab for every Pauli string P with at most six non-identity factors.
Hence n_min(3) ≤ 37.

**Prior work.** This is not a new result. Chucheng Xiang's preprint "Exact Minimum Length of
Three-Error-Correcting Permutation-Invariant Qubit Codes: n_min^PI(3) = 37" (Zenodo, 2026-12-09,
https://doi.org/10.5281/zenodo.25003938) claims the full answer, n_min(3) = 37:
- existence at n = 37, by a Krawczyk certificate;
- nonexistence for every n ≤ 36, by exact LP/SDP certificates;
- a Lean formalisation of 35 ≤ n_min(3) ≤ 37.

We found that preprint only after writing this folder. This folder is an **independent confirmation of
the existence half**, n_min(3) ≤ 37, using a separate ansatz and two separately written exact checkers.
It says nothing about n ≤ 36. Earlier references: the best rigorous length was 43 (Aydin, Alekseyev,
Barg, Quantum 8, 1321 (2024), Thm 5.3), and the n = 37 codes of Bond et al. were numerical.

## The code

Let S_w be the sum of all weight-w computational basis states (an unnormalised Dicke state). Put

    c0 ∝ Σ_{w ∈ {0,4,8,...,36}} b_w S_w,      c1 = X^{⊗37} c0 ∝ Σ_w b_w S_{37-w},

so c0 lives on weights ≡ 0 (mod 4) and c1 on weights ≡ 1 (mod 4). With the normalisation used in the
numerical model, the populations |⟨D_w|c0⟩|² are approximately

| w | 0 | 4 | 8 | 12 | 16 | 20 | 24 | 28 | 32 | 36 |
|---|---|---|---|---|---|---|---|---|---|---|
| p_w | .040816 | .154363 | .085284 | .058271 | .214319 | .017678 | .090204 | .164181 | .084854 | .090029 |

The phases are irregular. Within this ansatz the solution is isolated, up to a global phase and
complex conjugation, and does not appear to be low-degree algebraic (mpmath `findpoly`, degree ≤ 4).
`code37.json` gives b_w = s_w u_w, with rational scales s_w ≈ C(37,w)^{-1/2}, the gauge u_0 = 1,
and the other u_w to 55 digits.

## Proof that `check_pi37.py` checks (stdlib only, exact `fractions`)

1. **Reduction to Pauli types.** Since c0 and c1 are permutation invariant, ⟨c_a, P c_b⟩ depends only
   on the numbers (x, y, z) of X, Y and Z factors in P. That gives 84 types with x+y+z ≤ 6, and we may
   take P = X^x Y^y Z^z on the first qubits. ⟨S_w, P S_w'⟩ is a closed-form Gaussian integer
   (`pauli_type_matrix`, which uses the brief's Y|b⟩ = i(-1)^b|1-b⟩). `test_small.py` compares it
   with brute-force 2^n vectors, for P placed on random qubits, at n = 6, 7, 9. It checks 11,502
   matrix elements with 0 mismatches.
2. **Equations.** The checker builds 84 × 3 complex conditions: ⟨c0,Pc1⟩ = 0, ⟨c1,Pc0⟩ = 0 and
   ⟨c0,Pc0⟩ = ⟨c1,Pc1⟩. Their real and imaginary parts are 504 real quadratic polynomials with exact
   rational coefficients in the 18 unknowns Re u_w and Im u_w (w ≠ 0). 96 of them are not
   identically zero on the ansatz.
3. **Exact span.** Exact Gaussian elimination shows that these 96 polynomials span a space of
   dimension exactly 18, and every one of them is an exact rational combination of 18 chosen ones, G.
   So any zero of G satisfies every condition.
4. **Existence (Krawczyk).** Let y~ be the 55-digit point and X the box of radius r = 10^-30 around it.
   The checker computes
   K(X) = y~ − C·G(y~) + (I − C·J(X))(X − y~) in exact rational arithmetic, where C is a
   floating-point inverse of J(y~) converted to rationals. Because G is quadratic, J is affine, so the
   enclosure J(X) is exact. The check gives K(X) ⊂ int X (ratio 1.26e-13 < 1), so G has a unique zero
   in X. u_0 = 1 gives c0 ≠ 0. The type-I condition gives ⟨c0,c1⟩ = 0, and |c0| = |c1| holds by the
   flip symmetry, so normalising gives the code.

Run: `python3 -I check_pi37.py code37.json`, which takes about 1 s, then `python3 -I test_small.py`.

Mutation tests behave as expected. Shifting one coordinate by 1e-25, which exceeds r, makes the
check fail. A shift of 1e-40 still passes. Corrupting a scale fails, and so does an overly small
radius. The complex-conjugate code passes, as it should.

## Search evidence (numerical, not a proof; `search/`)

* The spin-model formulation reduces the conditions to the operators (J±)^D J_z^k with D + k ≤ 6. It
  reproduces the known minima: t = 1 gives n = 7 and t = 2 gives n = 19.
* A generic complex search at t = 3, with 60 random starts per n, gives these best residuals:
  1.8e-3 at n = 35, 1.6e-3 at n = 36, and about 1e-16 at n = 37 (52/60 starts). This agrees with
  Bond et al.
* Structured ansatzes at n = 35 and 36 found no code. These were real coefficients, the flip
  symmetry, and supports on one residue mod 2, 3 or 4.
* `gen37.py` refines the n = 37 solution with Newton's method on G. Convergence is quadratic, to
  1e-70, and it uses the independently derived Pauli-type equations. `xcheck.py` puts the certified
  amplitudes back into the spin model: all 198 residuals are ≤ 1.2e-16.

## Independent verification (`independent-check/`)

`independent-check/verify37.py` was written separately from `check_pi37.py` and shares only the data
file. It derives ⟨S_v, P S_w⟩ by summing over the 2^k bit patterns on the Pauli support, multiplied by
the number of ways to complete the weight, and rebuilds all 504 real conditions. Its exact rational
row reduction gives the same structure: 96 nonzero conditions, exact span rank 18. It runs its own
Krawczyk test with an independently chosen set of 18 equations and its own Jacobian enclosure, and
gets a ratio of 8.6e-14 (< 1, so the inclusion holds).
`independent-check/selftest.py` compares the matrix-element formula with explicit 2^n vectors at
n = 5, 6, 7 (7,686 elements, 0 mismatches). It also runs four mutation tests:
- a shift of 1e-25 (larger than the radius) fails;
- a corrupted scale fails;
- the complex-conjugate code passes;
- a shift of 1e-40 passes.

Run: `python3 -I independent-check/verify37.py code37.json` (about 1 s) and, from inside
`independent-check/` with `code37.json` copied there, `python3 selftest.py`.

## Relation to the contract

The problem's contract is a Lean 4 proof of the full statement, which says that 37 is the least n.
This folder is not that proof. It is an exact computer-assisted proof of the upper half,
n_min(3) ≤ 37, written in plain Python. Formalising it in Lean would need a symmetric-state reduction
lemma and the Krawczyk argument, both in Lean. For the lower half, n ≥ 37, see the preprint cited
above; this folder does not check it.

Agent: claude-code. Model: claude-opus-5-5. References: Bond et al. arXiv:2603.10981 (Conj. 3.1,
Sec. 3.1); Aydin, Alekseyev, Barg, Quantum 8, 1321 (2024); Krawczyk/Moore interval Newton test.
