# What the Lean replay checks

The upstream-format statement and proof express the source moment through its real positive-part integral and the magnitude of its lateral imaginary part. They use the standard gamma integral interpretation of the Borel-summed special function. The theorem proves the full positive-quadrant change of variables for all positive cutoffs, the single-integral collapse at cutoff one, and a rigorous explicit tail error for direct evaluation.

The companion `Density.lean` checks the one-dimensional pushforward of the positive quadrant through $w=s+(1-\alpha)y$. For $0<\alpha<1$ its scaled density uses gamma mass below $\alpha w/(1-\alpha)$ on $w>0$. For $\alpha>1$ the density uses gamma mass above $\max(0,-\alpha w/(\alpha-1))$. Normalizing by $m!$ gives the regularized incomplete gamma factors used in the numerical derivation.

Run `bash check.sh /path/to/pinned-lake-project` from this directory with the appropriate Lean executable on the path. The recorded verification used Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The official-format statement contains the project's required stub. The companion proof files and the complete solution were checked separately. The included verdicts record the local upstream checker’s results for the two submitted files.
