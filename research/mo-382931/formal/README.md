# Local Lean replay

The statement uses the standard Left to Solve statement-only placeholder. The proof is a different file and contains no placeholders. Run the upstream checker from an upstream repository containing these files, or run this package against the same pinned checker and Mathlib cache:

```sh
bash project_check.sh /path/to/open-math-agents /path/to/pinned/formal-conjectures
```

Run `bash dev_check.sh /path/to/pinned/formal-conjectures` to compile the pair directly during edits and check the independent [slope-matching lemma](Pasting.lean). Both wrappers require the pinned Lean toolchain and an installed Mathlib build. The project checker uses an isolated copy of the pinned checkout. See the [mathematical derivation and exact residual replay](../README.md) for the assumptions behind the trace identities and their application to the heat example.
