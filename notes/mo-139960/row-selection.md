# Exact row selection is NP-hard with just two columns

For a full-column-rank $L\times M$ matrix $X$ with $L>M$, use the Euclidean condition number $\kappa_2(X)=\sigma_1(X)/\sigma_M(X)$. Give a rank-deficient selection infinite condition number. For the $M\times L$ transpose, full **row** rank and the same $M$ singular values apply. In particular, the zeros in its $L\times L$ right Gram matrix are irrelevant. This addresses the overdetermined least-squares setting in divB’s question. [Original question, CC BY-SA 3.0](https://mathoverflow.net/questions/139960)

**Transposition preserves the objective for every subset.** If $X$ consists of the selected rows, the corresponding selected columns form $X^{\mathsf T}$. Its left Gram matrix is $(X^*X)^{\mathsf T}$, with the same eigenvalues as $X^*X$, including for complex entries. For $K\ge1$, the condition-number bound is equivalent to the existence of $t>0$ such that $tI\preceq X^*X\preceq K^2tI$. Algorithms for column selection apply when they select the required number of columns and use the full-row-rank condition number. Earlier work on choosing independent columns establishes hardness for a related problem. [Çivril and Magdon-Ismail (2009)](https://www.sciencedirect.com/science/article/pii/S0304397509004101)

**Deciding whether the optimal condition number equals one is already NP-complete for integer matrices with two columns and a specified number $L>2$ of selected rows.** Membership in NP follows by forming the $2\times2$ Gram matrix in exact integer arithmetic for a supplied subset and checking that it is a positive scalar multiple of the identity. The following reduction proves NP-hardness from binary-encoded PARTITION. [Karp (1972)](https://doi.org/10.1007/978-1-4684-2001-2_9)

Let $a_0,\ldots,a_{n-1}$ be positive integers, $n\ge1$, and let $S=\sum_i a_i$. Put

$$
b=4(n+S+1),\qquad C=b^n,\qquad M_i=b^{n+i+1},\qquad t_i=a_i b^{n-i-1}.
$$

For each item introduce these four integer rows:

$$
(M_i+t_i,0),\quad (M_i-t_i,0),\quad (0,M_i),\quad (0,t_i).
$$

Require exactly $3n$ rows out of $4n$. Every row lies on a coordinate axis, so both columns are orthogonal for every choice. The objective still distinguishes subsets by their column lengths. For positive inputs all these row amplitudes are nonzero, and each $3n$-row choice meets both axes.

Let $p_i,m_i,y_i,z_i\in\{0,1\}$ indicate the four choices. Set $c_i=p_i+m_i$ and $s_i=p_i-m_i$. Equality of the two diagonal Gram entries means

$$
C^2 b^2\sum_{i=0}^{n-1}(c_i-y_i)(b^2)^i + R=0,\qquad
R=\sum_i\left(2s_i a_i C^2+(c_i-z_i)t_i^2\right).
$$

Here $M_i t_i=a_i C^2$ and $0\le t_i\le C$. Consequently $|R|\le(2S+2n)C^2<C^2 b^2$. Since $R$ is divisible by $C^2b^2$, it must be zero. The remaining radix sum is zero. Each digit $c_i-y_i$ lies between $-1$ and $2$. Reduction modulo $b^2$ forces the first digit to vanish; division by $b^2$ and repetition gives $c_i=y_i$ for all $i$.

Now at most one horizontal row can be selected per item. There are at most $n$ of each of the two vertical types. Reaching $3n$ therefore requires exactly one horizontal row and **both** vertical rows for each item. Then $s_i$ is $+1$ or $-1$ and $R=0$ reduces to $\sum_i s_i a_i=0$. This is a partition. Conversely, the signs of any partition specify exactly those rows; their Gram matrix has two equal positive diagonals.

**Encoding cost.** All output entries have magnitude at most $2b^{2n}$. Each needs $O(n\log b)$ bits and there are $8n$ entries. Repeated squaring or repeated multiplication constructs the matrix in time polynomial in the input bit length. To make $L/N$ small, append horizontal rows whose squared norm exceeds the sum of the squared norms of **all** vertical rows. Such rows cannot participate in a condition-one selection. Adding polynomially many of them leaves the reduction polynomial, for example with $N$ quadratic in $L$.

Thus a general exact optimizer running in polynomial bit time, even with $M=2$, would imply $\mathrm P=\mathrm{NP}$. The reduction uses PARTITION and claims ordinary NP-hardness. It leaves room for approximation, pseudo-polynomial methods, and faster algorithms for the particular matrix structures arising in an application. Exhaustive evaluation checked 68,396 subsets across 69 small instances. For $(1,2,3)$, two of the 220 nine-row subsets are perfectly conditioned; for $(1,2,4)$, none is. [Independent checker](check-reduction.py)

The Lean proof verifies the rectangular spectral-window equivalence, the exact integer reduction, and the entry bound $2b^{2n}$. Counting the $8n$ encoded entries then gives the polynomial bit bound above. [Statement](statements/mo-139960.lean) · [Proof](proofs/mo-139960.lean)
