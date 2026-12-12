# Choosing eleven independent links for six sites

A network planner can use this result when any pair of six sites can be linked, exactly eleven links are available, and the goal is to maximize the probability that all six sites stay connected. Each link independently survives with the same probability `p`, where `0 < p < 1`. Parallel links are allowed and have separate failure states. Each working link carries traffic in both directions.

## Which links to install

Number the sites 0 through 5. Start with the fifteen possible unordered pairs and leave out the four pairs listed below. For example, 04 means the connection between sites 0 and 4.

| Common link survival probability | Omit these four pairs | Lean representative |
| --- | --- | --- |
| Below 1 − √2/2 | 04, 05, 12, 13 | `SixSimple.rep 6` |
| Above 1 − √2/2 | 01, 05, 14, 23 | `SixSimple.rep 8` |

At the crossing, approximately 29.29% link survival, either layout maximizes connectivity. Renumbering the sites or physical links and reversing endpoint order leaves the result unchanged. Neither optimum calls for repeated links. Actual networks with common-cause outages, unequal failure rates, different construction costs or forbidden routes need a separate comparison.

## What changes at the crossing

The table counts the sets of working physical links that connect all six sites. Each set of exactly `k` working links contributes `p^k (1 − p)^(11−k)` to reliability. Fewer than five working links can never connect the sites.

| Layout | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Shape 6 | 225 | 368 | 309 | 163 | 55 | 11 | 1 |
| Shape 8 | 224 | 370 | 310 | 163 | 55 | 11 | 1 |
| Upper bounds for loopless layouts with repeated links | 210 | 363 | 309 | 163 | 55 | 11 | 1 |

Shape 6 gains one working combination with five survivors. Shape 8 gains two with six survivors and one with seven. Subtracting the reliability of shape 8 from that of shape 6 gives `p^5 (1 − p)^4 (1 − 4p + 2p²)`. The sign changes once inside the interval.

## Lean results

In the namespace `OMA.S_arxiv_2407_20217`, the main statements are

* `SixMulti.optimal_design` bounds every six-site, eleven-link competitor by the indicated layout. It includes parallel links, self-loops and disconnected competitors.
* `SixMulti.optimal_iff` characterizes all optimal connected designs up to relabeling, including ties.
* `SixMulti.parallel_bounds` gives the four middle-count upper bounds for repeated non-loop links.
* `SixMulti.six_terminal` proves that every optimal connected design at this budget is a balanced weak subdivision of the Petersen graph.
* `SmallDominance.h4_through_six` proves the coefficientwise alternative for one through six sites and five more physical links than sites. It leaves larger budgets open.

## Checking the proof

From this directory, in the pinned WSL environment, run

```sh
bash check_module.sh SixMultiDesign
```

The generated Lean data is included. Regeneration is optional. Run `python -B SixMultiData.py` followed by `python -B SixMultiProofs.py` to rebuild the multigraph tables and grouped checks from the existing simple-network data. Python supplies candidate data. Lean checks the witnesses and the coverage arguments.

The starting point is the nine verified simple representatives in [SixSimple.md](SixSimple.md). A support is the collection of distinct site pairs used by one or more links. A connected six-site network has at least five distinct pairs once loops are excluded. For ten pairs, the checker verifies 990 ways to replace a link by a parallel copy in a simple representative. To handle smaller supports, 924 checked transitions carry support deletions from eleven pairs down to five. The proof reorders the independent physical labels so each pair appears once, followed by sorted extra copies. For five through nine distinct pairs this reduces the check to 17,307 assignments, including some equivalent or disconnected cases.

Each graph's 2,048 physical survivor sets occupy individual bits of a natural number. `SixMultiWord.lean` proves that making a copy of a link transforms this table correctly. `SixMultiPop.lean` proves an exact counting shortcut using base 65,536. The `SixMultiBlock` files split the finite checks into smaller compilations to limit memory. The largest memory requirement in a fresh replay comes from the earlier simple-network orbit proof.

