# Reducing the search for zeros of the assignment transform

[Proposed reduction](reductions/arxiv-2602.07563.R1.H3.R2.lean) · [Receipt 89807](https://lefttosolve.com/api/submissions/5a23bfe283399b6912da59a9) · [Larger project](https://lefttosolve.com/p/arxiv-2602.07563)

This is a contribution to [Wästlund's Conjecture 11](https://arxiv.org/pdf/2602.07563#page=28) through the [existing recursion step](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2602.07563.R1.lean). The conjecture concerns the minimum total cost of choosing $k$ pairs from two groups with $m$ and $n$ members. Pairs cannot share endpoints. The paper assumes independent mean-one exponential costs.

The following files passed the project's checker locally. Only the reduction was sent initially. The two proof files require that reduction to land first.

| Component | Conclusion | Local verdict |
|---|---|---|
| [Reduction](reductions/arxiv-2602.07563.R1.H3.R2.lean) | Separate transposition, large dimensions and a bounded region. | [Accepted](reduction-verdict.json) |
| [H1](proofs/arxiv-2602.07563.R1.H3.R2.H1.lean) | A table with the two group sizes exchanged exists with the same terminal value. | [Accepted](H1-verdict.json) |
| [H2](proofs/arxiv-2602.07563.R1.H3.R2.H2.lean) | For $m\ge 8 k^3$ there is no zero in the requested open disk. | [Accepted](H2-verdict.json) |
| H3 | It remains to check $k\le n\le m<8k^3$ for $k\ge 5$ in Lean. The complex variable is still unrestricted inside the disk. | Open |

### Why transposition matters

The original integral is symmetric under matrix transposition. H3 of the upstream reduction concerns a triangular array of complex values and does not assume the integral identity. Our argument proves symmetry from the recurrence alone. Nonzero denominators give a second array with the dimensions exchanged. Reflect $(i,j)$ to $(k-j,k-i)$ and multiply the entries of the two arrays by $(i-j)!z^{i-j}$. The weights balance the horizontal and vertical coefficients. Summing the resulting identity across each row cancels horizontal terms. The remaining quantity is the same on every row and equals the two terminal entries at the opposite boundaries. No division by $z$ is used.

See [the polynomial estimate](../dec12-assignment/wide.md) for H2 and the [assignment risk calculator](../dec12-assignment/README.md) for the related cost distribution.

### Replay

Use `python assemble.py --check` for a byte comparison against the modular source files. In the pinned project environment, `bash check.sh R2 H1 H2` stages a fresh checkout with the exact upstream files. Set MATHLIB_PROJECT to the pinned Mathlib checkout and OMA_CHECKER to the matching project checkout containing tools and data. Supply the [upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/arxiv-2602.07563.lean) at `statements/arxiv-2602.07563.lean` and its direct parent at `reductions/arxiv-2602.07563.R1.lean`. The verified Git blob IDs are `6979e5347712064105573b3ba33bb22e64e97e77` and `2179c94aa0dc5e15c9e902b785911eceafad4a45` respectively.
