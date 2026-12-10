# Exact residual certificate for MathOverflow 317311

The [source question](https://mathoverflow.net/questions/317311) asks why a sparse block iteration has spectral radius below one. The [project's statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-317311.lean) specifies the block entries used here. This independent supplement gives the exact worst-case error amplification of a computed residual and a direct solve through the block endpoints. It accompanies the existing project statement and proof work.

For a solver implementing these entries, the result gives a stopping threshold in the units of the unknown. The source specifies a matrix, with no continuum equation, material constants, or physical units. The numerical example is therefore a solver verification benchmark. A thermal use would additionally require a model that actually produces this discrete iteration and a separate check of its modeling and discretization error.

## Matrix and endpoint reduction

Index the \(p\ge1\) blocks from zero and the \(N\ge1\) rows of each block by \(r=0,\ldots,N-1\). A row takes \((r+1)/(N+1)\) times the **first** entry of the following block and \((N-r)/(N+1)\) times the **last** entry of the preceding block. An absent neighbor contributes zero. Call this matrix \(H\), and solve \(x=f+Hx\). For \(p=1\), \(H=0\), so \(x=f\).

For \(p\ge2\) put \(L=p-1\), \(\alpha=1/(N+1)\), and \(\beta=N/(N+1)\). For \(1\le j\le L\), let \(A_j\) be the last entry of block \(j-1\) and \(B_j\) the first entry of block \(j\). Let \(F_j,G_j\) be the corresponding entries of \(f\). The complete endpoint system is
\[
A_j=F_j+\beta B_j+\alpha A_{j-1},
\qquad B_j=G_j+\beta A_j+\alpha B_{j+1},
\qquad A_0=B_{L+1}=0 .
\]
For \(N=1\) an interior block's first and last entries are the same. The two equations for each such coordinate have the same right-hand side because \(F_{j+1}=G_j\) and \(\alpha=\beta\). Reconstruct any original row by adding \(f\) to its two weighted neighbors.

Define \(d_j=A_j-B_{j+1}\), \(A_0=0\). Subtraction gives
\[
\alpha(d_j-d_{j-1})=F_j+G_j,\qquad A_j-A_{j-1}=F_j-\beta d_{j-1}.
\]
Write \(P_0=0\) and \(P_j=\alpha^{-1}\sum_{k=1}^{j}(F_k+G_k)\). Since \(d_L=A_L\),
\[
d_0=\frac{\sum_{j=1}^{L}F_j-\beta\sum_{j=1}^{L}P_{j-1}-P_L}{1+\beta L}.
\]
A prefix sum then recovers all \(A_j,B_j\). The endpoint solve takes \(O(p)\) arithmetic operations and storage. Reconstructing a full result takes \(O(pN)\) arithmetic operations, or each component can be queried individually from the endpoint arrays. These counts exclude rational bit growth. The provided implementation uses exact rational arithmetic. Subtractions in the formula can cancel in floating point, so a floating-point implementation should evaluate or enclose its residual separately.

## Sharp certificate

With \(f=\mathbf{1}\), direct substitution solves the endpoint system:
\[
A_j=j[1+N(p-j)],\qquad B_j=(p-j)[1+Nj].
\]
Reconstructing the rows gives a positive vector \(w\) with \((I-H)w=\mathbf1\). Its entries are affine in the within-block row index. The first and last entries of the two exterior blocks that are outside the endpoint system both equal \(p\), and the endpoint values include \(A_L=(p-1)(1+N)\ge p\). Across the other endpoints \(B_j=A_{p-j}\). Thus
\[
W=\|w\|_\infty=
\begin{cases}
1 & (p=1),\\
\max_{1\le j\le p-1} j[1+N(p-j)] & (p\ge2).
\end{cases}
\]
For \(p\ge2\), evaluate the two nearest integers to \((Np+1)/(2N)\) after clipping to \([1,p-1]\).

Because \(H\) is nonnegative, its induced norm for \(\|v\|_w=\max_i |v_i|/w_i\) is \(1-1/W\). In particular \(\rho(H)\le1-1/W<1\) and the exact fixed point exists. For any candidate \(\tilde x\), compute \(r=(I-H)\tilde{x}-f\). For \(e=\tilde{x}-x\), let \(M=\max_i|e_i|/w_i\) and choose a maximizing row \(i\). Then
\[
Mw_i=|e_i|\le |r_i|+\sum_jH_{ij}|e_j|
\le\|r\|_\infty+M(w_i-1).
\]
It follows that \(|e_i|\le w_i\|r\|_\infty\) for every row. Hence \(\|e\|_\infty\le W\|r\|_\infty\), with equality for \(r=c\mathbf1\), since then \(e=cw\). Equivalently \(\|(I-H)^{-1}\|_\infty=W\). A properly bounded residual norm is needed to use this statement with rounded arithmetic.

After interpreting \(H\) as a substochastic transition matrix, \(w\) also gives the mean number of transitions until absorption, counting the final transition out of the domain. The two endpoint types describe a one-dimensional walk with memory of the last step. For related first-passage methods see [Marris and Giuggioli](https://arxiv.org/abs/2404.13360).

## Reproduce the decision and check the lemmas

Run `python benchmark/block.py` with Python 3 and NumPy. The small cases independently assemble the original dense matrix and compare the exact endpoint solution for nonconstant forcing against a dense numerical solve. They also compare a numerical spectral-radius estimate against the proved bound. The large case checks exact endpoint and affine-row identities without constructing the full matrix.

For \(p=200,N=10{,}000\), two million original rows reduce to 398 endpoint coordinates. The sharp amplification is \(W=100{,}000{,}100\). To guarantee absolute error at most \(0.01\) units at all rows, stop when the residual is at most \(0.01/100{,}000{,}100\), approximately \(9.99999\times10^{-11}\) units. A residual bounded by \(9\times10^{-11}\) guarantees error at most \(0.009000009\) units. A residual of \(5\times10^{-10}\) can yield exactly \(0.05000005\) units of error.

The Lean file checks the two endpoint polynomial identities, the prefix relation, and the componentwise residual and complex-eigenvalue bounds for any finite nonnegative real matrix admitting a positive unit forcing solution. The written endpoint reconstruction connects the original block matrix to those hypotheses. Use the pinned project Mathlib and Lean 4.33.1, with the read-only command below from the package directory.

```sh
LEAN_PATH="$(cd /path/to/pinned-project && lake env printenv LEAN_PATH)" lean formal/BlockIteration.lean
```
