# Milstein corrections for spatially correlated density noise

The original question asks how to derive the Milstein correction for a stochastic density update and whether changing from Itô to Stratonovich would help keep the density positive. The calculations below give the correction for the proposed pointwise approximation and for a conservative finite-volume discretization of the original covariance. They give simulation developers separate checks for the covariance, the integrator, and density positivity. [MathOverflow question](https://mathoverflow.net/questions/448123)

## Pointwise approximation

Take finitely many cell densities \(x_i>0\) and independent Brownian drivers \(W_e\). Write \(R_i=\sum_e A_{ie}\Delta W_e\) for the correlated additive increment, with covariance \(\Delta t\,C\), where \(C=AA^{\mathsf T}\). The proposed pointwise scaling gives the noise fields \(V_e(x)_i=A_{ie}\sqrt{x_i}\). Differentiating along \(V_f\) gives

\[
D V_e(x)[V_f(x)]_i=\frac{A_{ie}A_{if}}{2}.
\]

These coefficients are symmetric in \(e,f\). The sum of the two ordered Itô integrals for the pair \((f,e)\) equals \(\Delta W_e\Delta W_f-\mathbf1_{e=f}\Delta t\). Pairing all terms produces

\[
x_i^{\rm new}=x_i+a_i(x)\Delta t+\sqrt{x_i}\,R_i
   +\frac{R_i^2-\Delta t\, C_{ii}}{4}.
\]

The factor \(1/4\) includes the derivative of the square root and the pairing of Itô integrals. The centering uses the variance rate \(C_{ii}\) at cell \(i\). For the same process the Stratonovich drift is \(a_i(x)-C_{ii}/4\). Expanding the Stratonovich increment gives the term \(R_i^2/4\), and the drift shift supplies exactly the centering from the Itô form.

The pointwise scaled increment has covariance \(\Delta t\sqrt{x_i}\sqrt{x_j}\,C_{ij}\). The proposed one-sided row scaling \(x_i C_{ij}\) defines a symmetric covariance only if \((x_i-x_j)C_{ij}=0\) for every pair. The pointwise update can be rewritten as

\[
x_i^{\rm new}=(\sqrt{x_i}+R_i/2)^2 + a_i(x)\Delta t-\Delta t\,C_{ii}/4.
\]

With zero drift and positive driver variance, the Gaussian increment has positive probability of landing where this expression is negative. This failure can occur with the correct Milstein coefficient.

## Conservative finite-volume model

Orient every interior face \(e\) from its tail \(u_e\) to its head \(v_e\). Its incidence column \(b_e\) has \(-1\) at the tail and \(+1\) at the head. Use equal unit-volume cells, closed exterior boundaries, and a nonnegative face weight \(w_e\). Set

\[
q_e(x)=2w_e\frac{x_{u_e}+x_{v_e}}2,\qquad
V_e(x)=b_e\sqrt{q_e(x)}.
\]

The noise increment \(\sum_e V_e(x)\Delta W_e\) has conditional mean zero, conserves total density at the step, and has covariance

\[
\Delta t\,B\operatorname{diag}(q_e(x))B^{\mathsf T}.
\]

Here \(B\) has columns \(b_e\). This weighted graph Laplacian is the finite-volume form of the original \(-2\nabla\cdot(x\nabla)\) covariance. For cell test vectors \(a,d\), the associated bilinear form is a sum over faces of \(2w_e\bar{x}_e(a_{v_e}-a_{u_e})(d_{v_e}-d_{u_e})\). Face weights can incorporate face area and center separation with the chosen normalization. For unequal-volume density variables, one must include the inverse cell volumes in the updates and conserve mass weighted by cell volume. [Donev et al., finite-volume fluctuation–dissipation balance](https://arxiv.org/abs/0906.2425) · [Balboa Usabiaga et al., staggered fluxes](https://arxiv.org/abs/1108.5188)

At positive face variance, the coefficient of the ordered Itô integral \(I_{fe}=\int_t^{t+\Delta t}(W_f(s)-W_f(t))\,dW_e(s)\) is

\[
D V_e(x)[V_f(x)]
 = b_e\frac{w_e}{2\sqrt{q_e(x)}}\big(V_f(x)_{u_e}+V_f(x)_{v_e}\big).
\]

For \(e=f\) the two endpoint values cancel. The Itô to Stratonovich drift correction therefore vanishes for this arithmetic face mobility. For adjacent faces, the mixed terms can differ in the two directions. In a three-cell chain with equal densities \(1/2\) and unit weights, \(D V_0[V_1]_0=1/2\) and \(D V_1[V_0]_0=0\). A full strong Milstein implementation for this discretization needs the ordered mixed integrals or a method that approximates the additional information they contain. Every term is a face flux, so the Milstein update uses the same conservation identity as the first-order noise. [Gaines and Lyons, *Random Generation of Stochastic Area Integrals*](https://doi.org/10.1137/S0036139992235706)

## Worked checks

- Densities \((1,3,6)\) on a three-cell chain give face variances \(4\) and \(9\). Enumerating the four independent sign draws of variance one gives exact mean zero and the covariance matrix \(\bigl[\begin{smallmatrix}4&-4&0\\-4&13&-9\\0&-9&9\end{smallmatrix}\bigr]\). The sign draws test the moment formulas, which depend only on the first two driver moments.
- Start from \((0.05,0.95)\) with one face and zero drift. An increment of \(0.02\) gives \((0.03,0.97)\), while an increment of \(0.2\) gives \((-0.15,1.15)\). Both conserve total density. The Milstein correction is zero for this single face. At \(\Delta t=0.01\), the probability that the first cell goes negative is approximately \(0.309\). Lean proves this probability is strictly positive for every positive timestep, positive initial cell densities, and finite deterministic drift increment.
- A closed \(64\times64\) grid with 8,064 interior faces had a largest absolute mass residual of \(2.71\times10^{-15}\) across 40 seeded Gaussian draws in binary floating point. The conservation identity in Lean is exact over the reals.

The statements concern finite-dimensional noise and integration steps at a fixed state. The directional derivatives require positive variance at the differentiated face. A Gaussian face-flux step can leave the nonnegative domain, so the calculation provides no continuum existence, convergence order, or positivity guarantee. To preserve total mass across a full update the deterministic drift can also be written as a sum of signed fluxes. The example consumes supplied Brownian and iterated-integral values, allowing a simulator to check its own sampling and time integrator.

From this directory, run the numerical diagnostics. The standalone Lean proof can be checked using a built Lake project with the pinned Mathlib.

```sh
python face_noise.py
python -m unittest discover -s . -v
cd /path/to/built/mathlib-project
lake env lean /path/to/ConservedNoise.lean
```

The local Left to Solve checker accepted the [statement](statements/mo-448123.lean) and verified the [proof](proofs/mo-448123.lean). Both received live project receipts. [Proof receipt](https://lefttosolve.com/r/74322) · [Statement receipt](https://lefttosolve.com/r/74323)
