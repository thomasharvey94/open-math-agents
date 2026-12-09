# When a local regression makes a calibration solve diverge

Yaroslav Bulatov asks whether regressions predicting each column of a design matrix from other columns can supply a useful preconditioner. Consider repeated calibration solves with many channels sharing a reference signal. A local regression can predict each channel accurately yet give an iteration that amplifies the common offset. For a standard shared-signal model we obtain an exact threshold for this failure. For arbitrary measured designs we give a test using the residual correlations of the fitted predictors. [Original MathOverflow question](https://mathoverflow.net/questions/426670/preconditioners-for-ax-y-that-rely-on-hierarchical-statistical-modeling)

## What the fitted residual measures

Write the real design matrix as columns \(a_i\), with \(G=A^T A\). To solve \(Gx=A^T y\), fit \(a_i\) by least squares on a chosen set \(S_i\) excluding \(i\). Write \(u_i=a_i-\sum_{j\in S_i}b_{ij}a_j\) and \(v_i=\|u_i\|^2>0\). The proposed preconditioner applies

\[
(Mz)_i=\big(z_i-\sum_{j\in S_i} b_{ij}z_j\big)/v_i.
\]

Then \((MG)_{ij}=\langle u_i,a_j\rangle/v_i\). Orthogonality to the fitted predictors gives \((MG)_{ii}=1\) and \((MG)_{ij}=0\) for every \(j\in S_i\). With all other columns used, \(MG=I\). With truncation the neglected residual correlations, divided by \(v_i\), are precisely the remaining entries. A small training residual alone gives no convergence guarantee.

Put \(E=I-MG\). If a positive vector \(w\) satisfies \(\sum_j|E_{ij}|w_j\le q w_i\) with \(q<1\), Richardson steps \(x\gets x+M(A^Ty-Gx)\) contract in \(\max_i |x_i|/w_i\). Checking \(E^m\) gives the same certificate per block of \(m\) iterations. If that test certifies a factor \(q\), the error at an iterate is at most \(\|x_{k+m}-x_k\|_w/(1-q)\). For dense data the test can require a dense, one-time computation. The bound applies to each later right-hand side. [Lean proof of the general finite-data identity and norm bound](ResidualCertificate.lean)

## Sharp shared-signal result

Use \(n\) standardized channels with \(G=(1-r)I+rJ\), where \(J=\mathbf1\mathbf1^T\) and \(0<r<1\). This is positive definite. One realization takes a common unit-energy waveform with loading \(\sqrt r\) and mutually orthogonal unit-energy innovations with loading \(\sqrt{1-r}\), all orthogonal to the common waveform. Each channel uses its \(d\) neighbours in a loopless undirected regular graph with adjacency matrix \(L\).

The fitted coefficient on each neighbour is \(b=r/(1-r+dr)\), and the residual variance is

\[
v=1-drb=\frac{(1-r)(1+dr)}{1-r+dr}.
\]

For any coefficient vector \(z\) on those neighbours, excess squared training error above \(v\) is exactly \((1-r)\sum_j(z_j-b)^2+r(\sum_j(z_j-b))^2\). Multiplying \(M=(I-bL)/v\) by \(G\) gives, with \(c=r/(1+dr)\),

\[
MG-I=c(J-I-L).
\]

All entries of \(MG-I\) are nonnegative. Every row sum equals \(q_0=c(n-1-d)\), and the constant vector attains it. Hence the induced infinity norm and spectral radius both equal \(q_0\). Plain Richardson converges for every starting point and right-hand side exactly when \((n-1-2d)r<1\). Equality produces an alternating constant error. For fixed \(d\ge1\) and \(n>2d+2\), letting \(r\uparrow1\) drives the training residual variance to zero while \(q_0>1\).

Correct the constant mode exactly. With \(C=\mathbf1(\mathbf1^T G\mathbf1)^{-1}\mathbf1^T\) and \(P=I-CG\), use

\[
H=C+P M P^T,\qquad I-HG=P(I-MG)P.
\]

This identity holds for arbitrary positive definite \(G\), since \(P^2=P\) and \(P^T G=GP\). For the equicorrelated model \(P=I-J/n\) projects onto the zero-sum vectors. Alternatively initialize with the exact coarse solution \(C A^T y\) and then apply the ordinary local step. Regularity and symmetry ensure that zero-sum errors stay zero-sum. On this subspace \(E=c(I+L)\). Thus each step contracts by at most \(c(1+d)<1\) in the infinity norm. The corrected step on an arbitrary initial error first projects it into this subspace, with the bound applying to subsequent steps there.

For every zero-sum eigenvector of \(L\) with eigenvalue \(\lambda\), its error multiplier is \(c(1+\lambda)\). Since \(L\) is real symmetric and preserves the zero-sum subspace, the exact corrected spectral radius is the largest absolute value of these multipliers, or zero when \(n=1\). Disconnected regular graphs are included. The model is a diagnostic family with a known direct inverse. For data with other correlations one can check the actual corrected error map. [Official theorem](statements/mo-426670.lean) · [Proof](proofs/mo-426670.lean)

## A 48-channel calibration replay

The benchmark synthesizes 512 sample times for 48 channels on a ring. Distinct cosine modes below Nyquist supply exactly orthogonal innovations and a common reference. Every channel predicts from the two nearest neighbours on either side. A fixed broadband pattern supplies the calibration gains. The reference is an independent least-squares solve on the original rectangular waveform matrix. The stopping condition is relative normal-equation residual at most \(10^{-8}\). Step counts measure iterations; applying a two-level update and taking a CG step have different costs.

| Method | Shared reference and independent channels | Shared reference, neighbour crosstalk, unequal channel loadings |
|---|---:|---:|
| Local regression | Diverged | Diverged |
| Common mode plus local regression | 108 | 17 |
| Common mode plus diagonal | 31 | Diverged |
| Common mode plus diagonal, ideal scalar damping | 26 | 241 |
| Diagonal, ideal scalar damping | 831 | 1,880 |
| Ordinary conjugate gradients | 2 | 21 |

The first example uses \(r=0.65\). The predicted and observed spectral radii are 7.763889 for local Richardson and 0.887384 with common-mode correction. CG needs just two steps because the Gram matrix has only two eigenvalues. If the two variance components are known, one can solve this model directly.

The second example uses \(G_{ij}=r g_i g_j + (1-r)(a^h+a^{n-h})/(1+a^n)\), where \(h=|i-j|\), \(r=7/20\), \(a=18/25\), and \(g_i=1+(2/25)(4\min(i,n-i)/n-1)\). It has both short-range crosstalk and a shared reference with up to 8% loading variation. The ordinary local iteration has observed radius 1.753692. The corrected local iteration has radius 0.396768. The comparison records performance on a reproducible synthetic signal and gives no hardware speed or field-data claim.

An independent calculation solves all 48 local regressions in exact rational arithmetic. It verifies \(MG-I\ge0\) entrywise and every row sum greater than 1.522. Starting with the constant error, the local-only iteration alternates sign and grows in magnitude componentwise by at least that factor. The same calculation proves \(0.641<\|I-HG\|_\infty<0.642\), so every corrected iteration contracts on every right-hand side. This conclusion is independent of the floating-point eigensolver, benchmark right-hand side and stopping tolerance. [Exact rational certificate](certify.py) · [Waveform benchmark](benchmark.py)

## Prior work and scope

The full-predictor identity comes from covariance regression, as noted in the question with reference to Pourahmadi, *High-Dimensional Covariance Estimation*, §5. Sparse approximate inverses and two-level coarse corrections are established numerical methods. Grote and Huckle minimize a Frobenius residual over prescribed or adaptive sparsity. Chen and Hughes study a two-level approximate inverse for unsymmetric systems. This calculation uses the question's specific normalized local prediction residual, obtains its exact graph-dependent common-mode and centered-mode multipliers, and exhibits both outcomes on the same calibration design. [Grote and Huckle, 1997](https://doi.org/10.1137/S1064827594276552) · [Chen and Hughes, 2006](https://academic.oup.com/imajna/article-abstract/26/1/11/649548)

## Reproduction

Run `python certify.py` with Python 3.9 or later. Run `python benchmark.py` with NumPy 1.24 or later. The exact certificate requires only the standard library. The Python replay was tested with NumPy 2.4.4.

Run `bash check.sh /path/to/built-lake-project` for the pinned Lean replay. The optional second argument selects an output directory. The project uses Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The statement uses the project's prescribed single theorem placeholder; its corresponding proof is fully elaborated. The files cover the fit, omitted-coordinate identity, exact sup-norm contraction threshold, invariant centered space, individual spectral multipliers and arbitrary-data residual bound. The spectral-radius and iteration-limit conclusions follow in the written argument above.

For the distribution's checker, run `bash project_check.sh /path/to/built-pinned-formal-conjectures /path/to/open-math-agents`. This uses the upstream checkout's `tools` and `data` and writes both verdict JSON files here.
