# Shift-invert preconditioning for a factored graph Laplacian

Jeff describes a four-million-vertex graph with Laplacian $L=D-SBS^{\mathsf T}$. The matrix $S$ has about ten million columns and forty million stored entries. Shift-invert Arnoldi applies $A^{-1}$ for $A=L+cI$, so the cost of many inner solves dominates the eigenvector calculation. [MathOverflow 143288](https://mathoverflow.net/questions/143288)

## Shifting a spectral approximation

For a symmetric positive semidefinite $L$, if $\alpha L\preceq P\preceq\beta L$, adding $cI$ with $c\geq 0$ gives

$$
\min(\alpha,1)(L+cI) \preceq P+cI \preceq \max(\beta,1)(L+cI).
$$

For $c>0$ and $\alpha>0$, this yields a generalized condition number at most $\max(\beta,1)/\min(\alpha,1)$. In the usual range $0<\alpha\leq1\leq\beta$, the original constants suffice. A diagonal shift adds at most one stored entry per row. Constructing a sparsifier with access only to $S$ and $B$ is a separate computational problem. Classical graph sparsification constructs sparse quadratic approximations from the graph and its edge weights. [Spielman–Teng](https://doi.org/10.1137/08074489X), [Spielman–Srivastava](https://doi.org/10.1137/080734029)

Project the outer iteration and right-hand sides onto the mean-zero subspace. The shift adds the same constant to every unit-vector Rayleigh quotient there, so its minimizers are exactly the Fiedler minimizers. The inverse eigenvalue for a Laplace eigenvalue $\lambda$ becomes $1/(\lambda+c)$. For a simple Fiedler eigenvalue, the separation from the next inverse eigenvalue is $(\lambda_3-\lambda_2)/((\lambda_2+c)(\lambda_3+c))$. A disconnected graph can have additional null directions in the mean-zero subspace. A repeated Fiedler value specifies a subspace.

For an approximate inner solution $z$ and residual $r=b-Az$, the checked Euclidean bound is $\|z-A^{-1}b\|_2\leq\|r\|_2/c$. On the mean-zero subspace, any certified positive lower bound on $\lambda_2+c$ can replace $c$ by the same argument. The elementary graph bound $x^{\mathsf T}Lx\leq 2d_{\max}\|x\|_2^2$ gives an unpreconditioned mean-zero condition bound $(2d_{\max}+c)/(\lambda_2+c)$ for a nonnegative symmetric adjacency with $d_{\max}$ the maximum row sum.

## Sparse lift from nonnegative factors

Assume $S\geq 0$ entrywise, $B\geq 0$ entrywise and $B=B^{\mathsf T}$. These assumptions must be checked on the given factors. Define the feature mass $m_a=\sum_i S_{ia}$, degree factor $r_a=\sum_b B_{ab}m_b$, feature conductance $G_{ab}=m_a B_{ab}m_b$, and attachment conductance $S_{ia}r_a$. The sparse lifted quadratic form is

$$
F(x,y)=\sum_{ia} S_{ia}r_a(x_i-y_a)^2+\frac12\sum_{ab}G_{ab}(y_a-y_b)^2.
$$

Let $\mu_a=\sum_i S_{ia}x_i/m_a$ when $m_a>0$, with arbitrary value when $m_a=0$. Expanding the conditional squared differences gives $F(x,\mu)=x^{\mathsf T}Lx$. Routing each original pair through its two feature vertices gives

$$
(x_i-x_j)^2\leq3\big((x_i-y_a)^2+(y_a-y_b)^2+(y_b-x_j)^2\big).
$$

Multiplying by $S_{ia}B_{ab}S_{jb}$ and summing proves $x^{\mathsf T}Lx\leq3F(x,y)$. The Lean proof attains the minimum in $y$ by clamping every feature value to an interval containing all entries of $x$ and minimizing the continuous energy on the resulting compact box. It covers zero-mass features and empty finite dimensions. The shifted Schur complement $P_c$ therefore satisfies $A/3\preceq P_c\preceq A$. Diagonal $B$ makes the Schur complement exact. With $S=I_2$, $B_{12}=B_{21}=1$, $B_{11}=B_{22}=0$ and $x=(1,-1)$, the unshifted energies are $4$ and $4/3$. This ratio remains arbitrarily close to three for positive shifts small compared with the edge weight. The path inequality is an instance of support theory. Minimization is the energy definition of a graph Schur complement. [Boman–Hendrickson](https://doi.org/10.1137/S0895479801390637), [Dörfler–Bullo](https://motion.me.ucsb.edu/pdf/2011d-db.pdf)

Write $M=\operatorname{diag}(m_ar_a)$ and $Q=M-G$. A feature with $m_ar_a=0$ has zero attachments and zero feature conductances. Delete these features before solving, so that $M+Q$ is positive definite. The remaining sparse lifted system is

$$
\begin{bmatrix} D+cI & -S\operatorname{diag}(r) \\ -\operatorname{diag}(r)S^{\mathsf T} & 2M-G\end{bmatrix}
\begin{bmatrix} x \\ y \end{bmatrix}
=\begin{bmatrix} b \\ 0 \end{bmatrix}.
$$

The first block of its solution applies $P_c^{-1}$ to $b$. The lifted graph uses $O(\mathrm{nnz}(S)+\mathrm{nnz}(B)+n+m)$ stored entries. Explicit Schur complementation can create fill, and a sparse factorization of the lifted system can itself fill. The condition number bound controls exact preconditioned iterations. Elapsed time also depends on lift construction, fill, and the cost of applying the preconditioner. Compare against matrix-free multiplication with $D-S(B(S^{\mathsf T}x))$ and a cheap diagonal preconditioner.

## Further quantitative bounds

If $Q\preceq uM$ for $u\geq0$, the constant $3$ improves to $1+u$. Write $V=\sum_a r_a\sum_i S_{ia}(x_i-\mu_a)^2$. Then $E=V+\|\mu\|_Q^2$, while $F=V+\|\mu-y\|_M^2+\|y\|_Q^2$. Cauchy–Schwarz gives

$$
\|\mu\|_Q^2
\leq\big(\sqrt u\,\|\mu-y\|_M+\|y\|_Q\big)^2
\leq(1+u)\big(\|\mu-y\|_M^2+\|y\|_Q^2\big).
$$

Any upper spectral bound on $M^{-1/2}QM^{-1/2}$ on active features is suitable. The ordinary normalized Laplacian bound is $u\leq2$. Diagonal $B$ gives $u=0$.

For a fixed symmetric positive definite approximate inverse action $J$, if $(1-\epsilon)P_c^{-1}\preceq J\preceq(1+\epsilon)P_c^{-1}$ with $0\leq\epsilon<1$, congruence by $A^{1/2}$ bounds the condition number of $A^{1/2}JA^{1/2}$ by $(1+\epsilon)/(1-\epsilon)$ times the bound for the exact inverse action. A variable-tolerance inner iteration needs an analysis of its varying action. The separate Lean companion checks the $1+u$ energy comparison and the fixed inverse action’s multiplicative bounds under congruence.

## Replay

Use the Lean toolchain declared by Formal Conjectures and populate its Mathlib cache with `lake exe cache get` at upstream commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Run `bash replay.sh /path/to/formal-conjectures` from this directory. The script compiles the problem statement and the proof in a temporary directory and prints the proof's axioms. It also compiles and audits `NormalizedLift.lean` when that companion is present. The standalone statement has the usual Left to Solve theorem stub. [Pinned Formal Conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)
