# Six sites and eleven distinct links

Suppose a planner has six sites, eleven independent links with common survival probability `p`, and a choice of at most one link per pair. The goal is to keep every site connected. For `0 < p < 1`, the kernel-checked rule in `SixSimple.optimal_design` is to start from the complete network on sites 0 through 5 and omit four pairs.

| Survival probability | Omit these pairs | Shape |
| --- | --- | --- |
| Below 1 − √2/2 | 04, 05, 12, 13 | 6 |
| Above 1 − √2/2 | 01, 05, 14, 23 | 8 |

At equality, either choice is optimal. Here 04 means the link from site 0 to site 4. The assumption about independence and equal probabilities matters. The result does not cover parallel links, link costs, or correlated outages.

## Verification

* `SixSimple.covered` in `SixSimpleOrbit.lean` uses a sorted table of 1,365 distinct four-pair omissions, exactly 15 choose 4. Lean checks every omitted set, vertex permutation and transported link.
* `SixSimpleRelabel.lean` converts the certificate into vertex and physical-edge bijections for every simple design. The theorem `simple_iff` gives the natural loopless and no-parallel-links characterization.
* `SixSimpleCounts.lean` checks connectivity for nine representatives across all 2,048 survivor sets per representative. Each bit corresponds to a physical state. The theorem `profile_checked` links this computation to the original survivor counts.
* `SixSimpleWinners.lean` identifies the two candidates as balanced Petersen contractions. Shape 8 dominates every other representative except 6 and 8 at every survivor count, strictly at five surviving links.
* `SixSimple.lean` gives `h4_six_simple` in the original powerset formulation and combines the bounds with `SixSwitch.lean` for the optimal choice.

From this directory, run `bash check_module.sh SixSimple` in the pinned WSL environment. The checked-in data can be regenerated using `python SixSimpleData.py`. The Python generator is outside the trusted proof. All facts about the generated data used in the final theorems are checked by Lean.

