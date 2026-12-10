# How many noisy linear readings are worth taking?

A calibration system measures an unknown vector \(x\) with \(\|x\|_2\le1\). Each of its \(m\) readings has independent standard Gaussian noise and a chosen sensitivity row of Euclidean norm at most one. The loss is squared Euclidean reconstruction error. The designer wants to minimize the worst expected loss over the unit ball, as specified in the author's second edit. [Original question](https://mathoverflow.net/questions/299017)

| Engineering decision | Guaranteed result |
|---|---|
| Fewer readings than unknown coefficients, \(m<n\) | Every design and measurable reconstruction has worst-case risk at least 1. Returning the origin attains 1. |
| \(m\ge n>0\), linear reconstruction | A unit-norm tight frame followed by shrinkage attains the exact best risk \(n^2/(m+n^2)\). |
| Required risk \(n/(n+2)\), arbitrary reconstruction | The smallest reading budget is exactly \(2n\). For eight channels, 15 readings have minimax risk above 0.80662. Sixteen suffice for risk 0.8. [Proof](design/README.md) · [Exact replay](design/reading_budget.py) |
| Eight coefficients, required risk 0.01 | At least 6,238 readings are necessary even with nonlinear estimation. A repeated-coordinate design meets the target with 6,336. [Smooth-prior lower bound and replay](design/high_precision.py) |
| One coefficient, required risk 0.17 | The exact minimum is four readings with nonlinear reconstruction, or five readings with linear reconstruction. At four readings the unrestricted optimal risk lies between 0.16072585 and 0.16246232. [Calibration certificate](calibration.py) |

The unrestricted minimax problem in any fixed positive dimensions also has a convergent finite optimization with explicit errors. It takes a finite net over sensing designs, so its cost grows quickly with dimension. The construction below approximates the answer to any prescribed accuracy. A closed form for the unrestricted optimal design in all dimensions remains open here.

## The unobservable direction

If \(m<n\), every \(A\) has a unit null vector \(u\). The two signals \(u\) and \(-u\) give the same data law. For any reconstruction \(b\), their average squared loss is \(1+\|b\|^2\). Taking expectations bounds the worse of the two risks below by 1, even for rules with infinite risk. The zero reconstruction attains it for every additive noise probability law. The [official statement](statements/mo-299017.lean) and [proof](proofs/mo-299017.lean) use the extended nonnegative integral to include infinite risk.

## The optimal linear design

Write the reconstruction as \(By\). Its risk at \(x\) is \(\|(BA-I)x\|^2+\|B\|_F^2\) by the first two moments of white noise. The official [Gaussian risk lemma](proofs/mo-299017.lean) proves this equality starting from an integral over independent standard Gaussian measurements. At the coordinate unit vectors, the average risk is at least

\[
 \frac1n\sum_j (1-v_j)^2+\sum_{ji} B_{ji}^2,\qquad
 v_j=\sum_i B_{ji}A_{ij}.
\]

For any scalar \(u\), expand the nonnegative squares \((1-v_j-u)^2\) and \((\sqrt n B_{ji}-uA_{ij}/\sqrt n)^2\). Summing them bounds this expression below by \(2u-u^2(1+\|A\|_F^2/n^2)\). The row constraints imply \(\|A\|_F^2\le m\). Choosing \(u=n^2/(m+n^2)\) gives the linear lower bound. For a matrix with \(A^TA=(m/n)I\), the reconstruction \(B=nA^T/(m+n^2)\) attains it on every unit vector. The coordinate risk inequalities and tight-frame upper bound appear in the same [official proof](proofs/mo-299017.lean).

Such a real matrix exists for every \(m\ge n>0\). For \(m=n\) use the identity. For \(n<m\) take \(\lfloor n/2\rfloor\) distinct sine/cosine frequency pairs from the real orthonormal \(m\)-point Fourier basis, omitting the constant and Nyquist frequencies. Add the constant column for odd \(n\). Each pair contributes \(2/m\) to every row's squared length and the constant contributes \(1/m\). Scaling by \(\sqrt{m/n}\) gives the required row lengths and Gram matrix.

## Approximating the unrestricted optimum in all fixed dimensions

Project every estimate into the signal ball first, which weakly improves its loss. The loss then lies in \([0,4]\). Let \(\mathcal A\) cover each admissible sensing row within Euclidean distance \(\delta_A\), and let \(X\) cover the signal ball within \(\delta_X\). All grid representatives must themselves be feasible. Cartesian grids rounded coordinatewise toward zero give an explicit construction. Partition \([-M,M]^m\), \(M>1\), into cubes of side at most \(h\). Denote these cubes by \(b\); faces can be assigned either way.

For \(A\in\mathcal A\), \(s\in X\), and Gaussian density \(g_s(y)=\phi_m(y-As)\), form \(p^-_{sb}=|b|\inf_b g_s\) and \(p^+_{sb}=|b|\sup_b g_s\). Nearest and farthest distances to a rectangular box give both values. Gaussian tail bounds give \(\Pr_s(Y\notin[-M,M]^m)\le\tau=\min(1,2m e^{-(M-1)^2/2})\), since each coordinate of \(As\) has absolute value at most one. Compute

\[
 V_A=\min_{\|a_b\|\le1}\max_{s\in X}\sum_b p^-_{sb}\|a_b-s\|^2,\qquad
 V=\min_{A\in\mathcal A}V_A .
\]

Each inner problem is finite convex quadratic optimization. One can instead enumerate a \(\delta_U\)-net of feasible output actions, with an additive error at most \(4\delta_U\) in the value, since \(\sum_b p^-_{sb}\le1\). Finite rational precision is sufficient: round lower weights downward, upper weights upward and account for the resulting gap explicitly.

Set \(D=\max_{A,s}\sum_b(p^+_{sb}-p^-_{sb})\). The unrestricted global minimax risk \(R_*\) obeys

\[
 V-2\sqrt m\,\delta_A \ \le R_* \le\
 V+4(D+\tau)+(4+2\sqrt m)\delta_X .
\]

For the lower bound take any decision rule \(f\). In each box let \(a_b\) be the Lebesgue average of its projected values. Jensen's inequality with the constant subdensity gives \(\int_b g_s\|f-s\|^2\ge p^-_{sb}\|a_b-s\|^2\). This holds for every grid signal at once. Replacing a feasible design by its rowwise neighbour shifts the observation mean by at most \(\sqrt m\,\delta_A\). Pinsker's inequality and the equal-covariance Gaussian divergence give a total variation distance at most half that value. A \([0,4]\)-valued loss changes in expectation by at most \(2\sqrt m\,\delta_A\).

For the upper bound use the minimizing actions on their boxes and any ball-valued action outside. Replacing lower box masses with true masses and including the tails costs at most \(4(D+\tau)\). Moving from a parameter to its nearest grid point changes squared loss pointwise by at most \(4\delta_X\), and shifts the Gaussian experiment by at most \(2\sqrt m\,\delta_X\) in risk. All constants are uniform in the design. Choose \(M\) to control \(\tau\), then shrink the other meshes. On a fixed box the Gaussian density has globally bounded gradient, so \(D\le (2M)^m\sqrt m\,h (2\pi)^{-m/2}e^{-1/2}\) tends to zero. An audited convex primal and dual pair or exhaustive action-grid evaluation can certify the finite optimization gap. The argument allows arbitrary measurable decision rules.

## Four readings and one bounded coefficient

For one parameter the maximal-gain design \(A=(1,\ldots,1)^T\) is optimal even among nonlinear reconstructions. Its sufficient statistic is \(Y=x+Z/\sqrt m\). A design with gain vector \(a\), \(\|a\|^2\le m\), can be simulated from it by returning \(aY+\eta\), where \(\eta\) is an independent centered Gaussian with positive semidefinite covariance \(I-aa^T/m\). Averaging the resulting estimates conditional on \(Y\) gives a deterministic rule with no larger squared risk. For the maximal-gain design, averaging over the independent Gaussian residual likewise loses no information.

For \(m=4\), the checker puts prior masses \(2898,4204,2898\), normalized by 10,000, on \(-1,0,1\). It partitions \([-5,5]\) into intervals of width \(1/500\). In every interval the minimum of each of the three Gaussian densities is at the farthest endpoint. Replacing the densities with these constants gives a Bayes-risk lower bound even for an estimator allowed to depend on the exact observation. The weighted posterior mean minimizes this subdensity's pointwise loss. The deployed estimator uses that mean rounded down to five decimal places and the appropriate endpoint signal outside the table. All its actions belong to \([-1,1]\).

The upper bound covers every signal in the continuous ball. At each node of a parameter grid of spacing \(1/100\), the checker rounds up the probability of every observation bin and adds a loss bound for the omitted tails. For any bounded action function \(f\), differentiating \(R(x)=\int(f(y)-x)^2\phi_{1/2}(y-x)\,dy\) twice gives \(|R''|\le2+8\sqrt m+8m=50\). This uses the Gaussian score \(\sqrt m Z\) and second density derivative multiplier \(m(Z^2-1)\), with \(E|Z|\le1\) and \(E|Z^2-1|\le2\). Linear interpolation between adjacent risk bounds costs at most \(50/(8\cdot100^2)\). Gaussian derivatives times the bounded loss have integrable envelopes on the signal ball, justifying differentiation. The unobserved tails contribute less than \(8/2^{32}\), since the closest signal is eight noise standard deviations from the box edge.

The resulting outward-rounded enclosure is \([0.16072585,0.16246232]\). Repeating the Bayes lower calculation at three readings gives \(49885140434292927/250000000000000000>0.19954\). With fewer than three readings a designer can always leave extra readings unused. Therefore four is the exact minimum for risk 0.17 when arbitrary reconstruction is allowed. The best linear rule needs five, since its risks at four and five readings are \(1/5\) and \(1/6\). Fixed-point recurrences and alternating rational series bound every Gaussian density. A numerical search selected the prior; verifying the inequalities only requires that its weights form a probability measure. Classical bounded-normal-mean theory describes least-favourable priors for an isotropic experiment. This computation certifies the risk without assuming that the selected prior is least favourable. [Marchand and Perron](https://www.sciencedirect.com/science/article/abs/pii/S0167715202000895)

## Replay

Run the four-reading certificate with standard Python 3 from this directory.

    python -I calibration.py
    python -I calibration.py --readings 0.2 0.9 0.6 1.1
    python -I design/reading_budget.py
    python -I design/high_precision.py

The four example readings produce the exact estimate \(30159/50000=0.60318\). The risk guarantee is over independent repeats of the Gaussian measurement experiment.

For the local Lean proofs, provide a built formal-conjectures checkout at commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53 with Lean 4.33.1. For the upstream checker, also provide an open-math-agents checkout containing its tools and data.

    bash check.sh /path/to/built/formal-conjectures
    bash project_check.sh /path/to/built/formal-conjectures /path/to/open-math-agents
