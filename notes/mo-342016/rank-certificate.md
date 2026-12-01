# Certifying a near-full rank of a sparse integer matrix

Let $A$ have $n$ rows and $m$ columns. Suppose there is already a proof that $\operatorname{rank}_{\mathbb Q}A\le r\le n$. Adrien’s example has more than a million rows, roughly twice as many columns, and $k=n-r=34$. The methods below certify equality under that upper-bound premise. [Original question, CC BY-SA 4.0](https://mathoverflow.net/questions/342016)

**Start with sparse modular elimination if it fits in memory.** Reduce $A$ modulo a prime $p$. As soon as elimination has found $r$ pivots, the corresponding nonzero minor shows that the rational rank is at least $r$. A result below $r$ can reflect an unlucky prime. The best choice between elimination and a matrix-vector method depends on fill-in, available memory, and the matrix’s sparsity pattern.

**If the upper bound comes with explicit dependencies, use them.** Suppose a $k\times n$ full-row-rank matrix $Y$ is known with $YA=0$. Choose $k$ pivot columns of $Y$ and put them first by reordering the rows of $A$. Write $Y=[P\ Q]$ with $P$ invertible, and split $A$ into row blocks $A_0,A_1$. Then $A_0=-P^{-1}QA_1$, so deleting the $k$ pivot rows preserves the rank exactly. The remaining $r\times m$ matrix needs a full-row-rank test. Over a finite field, verify that $P$ remains invertible. This step requires actual relations in addition to the bound on their number.

## An exact completion test

Choose an integer $n\times k$ matrix $U$, integer weights $d_1,\ldots,d_m$, and a prime $p$. Test

$$
B=A\operatorname{diag}(d)A^{\mathsf T}+UU^{\mathsf T}\pmod p.
$$

If $B$ is nonsingular, then $\operatorname{rank}_{\mathbb Q}A=r$. Indeed, its integer determinant is nonzero. Over $\mathbb Q$, its columns lie in the sum of the column spaces of $A$ and $U$, which has dimension at most $\operatorname{rank} A+k$. Nonsingularity gives $n\le\operatorname{rank} A+k$, as required.

Conversely, if $\operatorname{rank}_{\mathbb Q} A=r$, one can choose $k$ standard coordinate columns whose images span the quotient by the column space of $A$. With that $U$, $[A\ U]$ has full row rank. Taking all weights equal to one gives a positive definite rational Gram matrix. Its determinant is a nonzero integer, so every prime not dividing it supplies a certificate. Knowing the coordinate columns in advance allows $UU^{\mathsf T}$ to be applied by adding only $k$ selected entries.

For a prime preserving rank $r$, uniform random $U\in\mathbb F_p^{n\times k}$ spans the missing quotient with probability $\prod_{j=1}^k(1-p^{-j})$. Conditional on this, Cauchy–Binet expresses $\det B$ as a nonzero multilinear polynomial of degree $r$ in the weights. Each nonzero term uses all $k$ columns of $U$ and $r$ columns from $A$; its coefficient is the square of a nonzero maximal minor. Distinct column sets give distinct monomials. Schwartz–Zippel bounds the conditional failure probability by $r/p$ for uniform weights in the field, or $r/(p-1)$ when weights are chosen uniformly nonzero. These bounds concern the completion. A subsequent projection can separately fail.

## Verifying nonsingularity from sparse products

There is no need to form the generally dense matrix $B$. Apply it to $x$ by computing $A(d\odot(A^{\mathsf T}x))+U(U^{\mathsf T}x)$. Each product costs $O(\mathrm{nnz}(A)+m+nk+n)$ field operations for explicitly stored dense $U$. To improve the chance of obtaining a cyclic scalar sequence, one may left-precondition by a cheap matrix $T$, for example a sampled diagonal, and use $C=TB$. Choose vectors $u,v$ and record the scalar moments $u^{\mathsf T}C^t v$ for $t=1,\ldots,2n$.

Take the shifted Hankel matrix $H_{ij}=u^{\mathsf T}C^{i+j+1}v$ for $0\le i,j<n$. It factors as $LCR$ with $L_{i,:}=u^{\mathsf T}C^i$ and $R_{:,j}=C^jv$. Hence $\det H\ne0$ proves $B$ is nonsingular, even if $T$ was not checked separately. Randomness is confined to finding witnesses. Replaying the moments and confirming the nonsingularity test is deterministic.

For a memory-efficient implementation, apply Berlekamp–Massey to those $2n$ shifted moments. Accept exactly when their linear complexity is $n$. To see why this criterion works, Cayley–Hamilton makes the infinite moment sequence satisfy a monic recurrence of order $n$. A relation of order $h<n$ fitting the $2n$ recorded terms gives at least $n$ consecutive zero residuals. The residual sequence obeys the same order-$n$ recurrence, so all later residuals vanish. Conversely, if $H$ is singular its dependent columns give precisely such a relation for the first $n$ residuals, and hence for the entire sequence. A failed projection is inconclusive. This explains the shift by one power of $C$, which ensures that the factorization actually contains $C$.

The reference implementation stores $O(\mathrm{nnz}(A)+m+nk+n)$ field elements, uses $2n$ black-box products and a quadratic-time scalar Berlekamp–Massey pass. These costs can still be substantial at $n=10^6$. Production alternatives include block Wiedemann and fast polynomial arithmetic. Black-box rank, determinant, and preconditioning techniques have a long history. [Kaltofen and Saunders (1991)](https://kaltofen.math.ncsu.edu/bibliography/91/KaSa91.pdf) · [Dumas, Kaltofen, Thomé and Villard (2016)](https://arxiv.org/abs/1602.00810)

**Small reproducible example.** A $5\times8$ integer matrix with four independent rows and a fifth equal to three times its first row minus its second was tested over $\mathbb F_{101}$. With upper bound four, 96 of 100 fixed seeds produced a certificate. With upper bound five, none did. The same program cross-checked 1,131 finite-field attempts against exact Gaussian elimination on small matrices. These frequencies describe this example. [Reference implementation](krylov.py)

The Lean statement and proof cover the necessary-and-sufficient completion criterion, the shifted-Hankel implication and the independent row-deletion lemma. The probability estimates and the Berlekamp–Massey argument are derived above. [Statement](statements/mo-342016.lean) · [Proof](proofs/mo-342016.lean)
