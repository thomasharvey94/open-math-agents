# Pinned Lean replay

The statement contains the standard statement-only placeholder. The corresponding proof has no placeholder. The checked characterization uses an explicit principal-system solution and positive discrete barrier. The five-point barrier and exact source-cell normalization are derived in the [main note](../README.md).

Run with the upstream verifier and its pinned formal-conjectures checkout:

```sh
bash project_check.sh /path/to/open-math-agents /path/to/pinned/formal-conjectures
```

For a direct compile during local edits, run
`bash dev_check.sh /path/to/pinned/formal-conjectures`. Both commands require the pinned Lean toolchain and a built Mathlib cache.
