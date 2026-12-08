# Exact sparse matrix–vector error

A numerical software engineer can use this calculation to test whether a product stays within a specified relative error when up to a given number of matrix entries may be corrupted. The required inputs are the original matrix, the vector, and the corruption budget. The calculator also returns a set of replacements that reaches the computed error. [Original question](https://mathoverflow.net/questions/130670) · [Left to Solve](https://lefttosolve.com/p/mo-130670)

## Model and calculation

An entry `aᵢⱼ` can be replaced by `0`, `−aᵢⱼ`, or `2aᵢⱼ`. Let `wᵢⱼ = aᵢⱼpⱼ`. In one row, the largest possible positive contribution from a chosen entry is `max(wᵢⱼ, −2wᵢⱼ)`. The largest possible negative magnitude is `max(−wᵢⱼ, 2wᵢⱼ)`. Every possible row error lies between the sums of the corresponding cell extrema, and either endpoint is attainable by picking each replacement independently.

For a budget of `k` entries in a row, sort each list of scores and sum its `k` largest items. Call the square of the greater sum `fᵢ(k)`. To distribute the overall budget across rows, use `D₀(b) = 0` and

```text
Dᵢ(b) = max { Dᵢ₋₁(b − k) + fᵢ(k) | 0 ≤ k ≤ min(b, column count) }.
```

Each row contributes its squared error independently. Remembering a maximizing `k` at each step gives the allocation and retaining the sort order gives the corresponding replaced entries. For a budget `β`, the exact worst-case squared relative error is `Dₘ(β) / ‖Ap‖₂²`, assuming `Ap ≠ 0`. The result bounds every outcome of uniformly located faults as well. It describes exact real arithmetic and allows the corruption to break matrix symmetry. It gives a deterministic error threshold and leaves the distribution of smaller errors unspecified.

For `m` rows and `n` columns, sorting costs `O(m n log n)` comparisons and the recurrence costs `O(m β min(β,n))` arithmetic operations for positive `β`, after capping `β` at `mn`. These are counts of operations on the inputs, whose rational bit lengths affect runtime.

## Example

Take an 8-by-8 matrix with diagonal entries 10 and ones connecting neighbors in a cycle, and multiply it by the all-ones vector. Each row returns 12. With at most two replacements the exact maximum relative error is `5/6`. Changing two diagonal entries in distinct rows from `10` to `−10` reaches it. The earlier bound from twice the sum of the two largest absolute weighted entries gives `40 / (12√8)`, which exceeds 1. The exact result certifies that every permitted corruption keeps the error below the magnitude of the original product. [Earlier triangle bound](https://github.com/lefttosolve2/open-math-agents/pull/128008)

## Formalization and existing work

`SparseMultiply.lean` proves the exact fixed-support error with an attaining matrix, the two top-score bounds for each row, and optimality and attainability of the budget recurrence for given row payoffs. `sparse_multiply.py` combines these steps into a rational calculator and returns a witness. `check_sparse_multiply.py` compares it against enumeration of every allowed replacement on small signed inputs and checks that each witness attains the reported value.

The earlier batch proposal #195204 already gives an equivalent row envelope and maximizes it over all supports. The rowwise sorts and budget recurrence compute that maximum without enumerating all supports. The batch also gives a probability bound, which uses a model of uniformly located faults. #128008 uses the triangle inequality and the global largest entry weights. [Batch proposal #195204](https://github.com/lefttosolve2/open-math-agents/pull/195204) · [Earlier proof #128008](https://github.com/lefttosolve2/open-math-agents/pull/128008)

From the workspace root, run `wsl -- bash .lefttosolve/dec08-applied/check.sh` to check Lean against the locally staged project, and `python -B .lefttosolve/dec08-applied/check_sparse_multiply.py` to run the exhaustive comparisons.
