# Integer length allocations below the radial cutoff

For $m=15q+r$ with $2\le r\le13$, a balanced Petersen network assigns length $q+1$ to $r$ kernel edges and $q$ to the other edges. This certificate checks small positive $q$ for which a continuous bound allowing arbitrary real lengths can be too loose. Each reported upper bound for an imbalanced integer allocation is the **componentwise minimum** of the indicated one or two actual balanced profiles. Thus the same balanced layout can be used across all checked degrees, including residues where the pointwise-best balanced design changes with the survival probability.

The separate radial proof covers every $q\ge2$ using a single comparison design per residue, and covers degrees 2, 3 and 6 at $q=1$. At $q=1$ this search checks degrees 4 and 5 for all twelve residues. The extended replay also passed all 160 comparisons of degrees 2 through 6 in the 32 residue and size pairs below the original radial cutoff, including the componentwise-minimum comparisons at the two-profile residues. Degree zero and degree one are constant at fixed total. The nearer sizes $r=0,1,14$ have their own certificates.

## Exact finite search

Fix a deletion count $k$. Let $F(x)$ be the sum of $\prod_{e\in S}x_e$ over connected $k$-edge deletions of the Petersen graph. The target $T$ is obtained separately by evaluating each supplied balanced pattern directly on these deleted sets. The search proves $F(x)\le T$ for every imbalanced integer vector of the stated total. The two-failure count is strictly lower for every imbalanced vector because it is the second elementary symmetric polynomial at fixed integer sum.

Every imbalanced vector either has a maximum $t\ge q+2$, or has a maximum at most $q+1$ and a minimum $t\le q-1$. Edge transitivity lets the search fix this maximum or minimum on one prescribed edge. The remaining coordinates therefore lie in $[0,t]$ in the first case and $[t,q+1]$ in the second. Split them in a fixed order, enumerating precisely the integral values compatible with the remaining sum and the two range bounds.

At a partial assignment with $n$ coordinates left and their sum $L$, let $u$ agree with the fixed coordinates and put $L/n$ in every remaining coordinate. Substituting the fixed prefix into the multilinear polynomial gives coefficients indexed by free-edge subsets. If the next free coordinate is fixed to $v$, the coefficient update is $H'(S)=H(S)+vH(S\cup\{e\})$.

Compute the integers $V=n^k F(u)$ and $D_j=n^{k-1}\partial_j F(u)$ for the free coordinates. Euler's identity and the supporting inequality for the concave matroid polynomial root $F^{1/k}$ show that the branch can be discarded if

$$W^k\le k^k V^{k-1} T n^k,\qquad
W=kV+\max\sum_j D_j(nx_j-L).$$

The maximum is over the continuous free-coordinate box with its given sum. Sort $D_j$ in decreasing order and distribute the available mass greedily, beginning with every coordinate at its lower bound. If $V=0$, nonnegative coefficients and the barycenter imply that every completion on this slice gives zero. If no valid tangent discard is found, the search continues to its children. Completed integer vectors are compared directly. [Concavity theorem of Anari, Oveis Gharan and Vinzant](https://arxiv.org/abs/1807.00929)

All successful discards use integer comparisons. A floating-point estimate can skip a discard attempt, causing more branching. Signed accumulators run with undefined-behavior traps enabled, and the final cross-powers are multiplied using a variable-length nonnegative integer representation. The C++ evaluator uses reachability on the operating support. The independent target generator constructs the support as adjacency lists in lexicographic edge order and counts every eligible subset. [Branch verifier](check.cpp) · [Balanced witness and job generator](jobs.py)

Run `python jobs.py --short` then `bash run.sh` for the 24 small-$q$ comparisons. For $r=2,\ldots,13$, the resulting degree-four target counts are 1,960, 2,448, 3,030, 3,714, 4,512, 5,443, 6,543, 7,779, 9,245, 10,845, 12,672 and 14,728. The degree-five targets are 3,844, 5,076, 6,614, 8,529, 10,884, 13,751, 17,350, 21,570, 26,844, 32,758, 39,888 and 48,128. Each line of output gives degree, $q$, residue, target, pass flag, visited nodes and certified terminal nodes. Run `python jobs.py` without the short option to generate the extended finite replay.
