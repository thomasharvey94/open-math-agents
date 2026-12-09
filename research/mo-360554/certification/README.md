# Lean certificate for Poisson truncation

`PoissonTruncation.probability_interval` proves the numerical interval for every nonnegative real mean \(\mu\), cutoff \(M\) with \(\mu<M+2\), and sequence of conditional probabilities \(p_m\in[0,1]\). Its target is the full series

\[
P=\sum_{m=0}^{\infty} e^{-\mu}\frac{\mu^m}{m!}p_m.
\]

The theorem gives

\[
\frac{H}{S+B}\le P\le\frac{H+B}{S+B},\qquad
S=\sum_{m=0}^M\frac{\mu^m}{m!},\quad
H=\sum_{m=0}^M\frac{\mu^m}{m!}p_m,\quad
B=\frac{\mu^{M+1}/(M+1)!}{1-\mu/(M+2)}.
\]

Lean checks summability, the geometric bound on the omitted mass, the identity between the mass series and the real exponential, and the normalized inequalities. `PoissonTruncation.interval_width` proves that the enclosure has width \(B/(S+B)\). The certificate accepts the conditional probabilities as inputs. The strip determinant in the general scan evaluator supplies them, and its derivation is in the accompanying scan write-up.

Run `python3 check_lean.py /path/to/built/mathlib-project` from the top of this package with the pinned Lean 4.33.1 environment. To check this theorem alone, use `lake env lean /path/to/PoissonTruncation.lean` from the pinned Mathlib project.
