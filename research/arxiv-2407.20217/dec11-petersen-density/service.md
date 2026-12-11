# Translating an all-site service target into a link rating

A network designer has 33 sites, 38 links, and a requirement that all sites remain connected with probability at least 99.9% over the mission. If component survival ratings are specified to one part per million, the minimum common rating that permits this target is **99.4390%**. The best network with components rated one tick lower reaches **99.899988171153%**. At the qualifying rating the design reaches **99.900024235330%**. The installed components can have different survival probabilities. It suffices that failures are independent and each component meets the common rating.

| Sites | Links | Target all-site survival | Lowest qualifying common rating at 1 ppm resolution |
|---:|---:|---:|---:|
| 6 | 11 | 99.9% | 92.4706% |
| 33 | 38 | 99.9% | 99.4390% |
| 121 | 126 | 99.9% | 99.8547% |

Run `python survival_spec.py 33 0.999` for the qualifying rating, the attainable service level on either side, and the corridor choice. The calculation uses the [computer-assisted optimality result](../dec11-reliability-result/README.md), which permits any physical link endpoints, including parallel links. It compares the candidate graphs at each tested rating using integer arithmetic, so a topology switch inside the search interval is allowed. If ratings are reported on a different grid, set `--divisions`; 10,000 corresponds to a one-basis-point step in probability. Site failures, geographical constraints and shared-cause failures would require a different model.

For a fixed topology, increasing one component's survival probability by an amount d increases all-site availability by d times the probability that this particular component decides connectivity. The latter probability lies between zero and one. Changing a set of independent link ratings therefore changes availability by at most the sum of their absolute changes. In particular, the worst case over independent ratings with specified lower and upper bounds occurs when all are at their lower bounds. The [Lean proof](../dec11-petersen-formal/SurvivalBounds.lean) establishes monotonicity and the sum bound for coordinatewise increases, and the [pivotal-link formula](../dec11-petersen-formal/Pivotal.lean) identifies the event being measured.

Lean also verifies that every fixed connected layout with at least two terminals has exactly one common survival rating for each service target from zero to one. For any nonempty finite list of permitted layouts, the lowest such rating is attained by a member of the list. These statements justify rating searches even when a planner restricts the list to geographically feasible layouts. [Unique rating for a layout](../dec11-petersen-formal/StrictRating.lean) · [Threshold for a menu of designs](../dec11-petersen-formal/DesignRating.lean)

## Scheduling two simultaneous outages

Take the fixed 33-site layout at its original 95% nominal component survival, and suppose two links must be held down for planned work. The remaining links keep their 95% independent survival over that window. Of the **703** unordered choices, **31** disconnect the network with certainty because both outages are on the same corridor. Among the remaining choices, all-site availability ranges from **65.3495%** to **76.9785%**. Only taking one link on corridor **(2,3)** and one on **(6,9)** attains that maximum. Each of those corridors contains two physical links, so there are four equivalent maintenance pairs.

Run `python planned_outages.py --example` to compare all pairs, or supply `--file network.json` with the same per-link format as the [replacement calculator](maintenance.md). The computation first holds one link down, then uses the exact conditional sensitivity of each second link. This includes dependence of their *connectivity effects* even though background failures are independent. [Exact paired-outage and procurement checks](check_service.py)
