# Choosing between two six-site networks

Six sites can be joined by eleven links in two competing layouts. Start with a complete six-site graph. In design A remove a path of three edges and a disjoint single edge. In design B remove two disjoint paths of two edges each. Under independent failures, design A is better when link survival exceeds $1-1/\sqrt{2}$, about 29.29%. Design B is better below that point, and the two tie at the threshold. The [Lean proof](SixSwitch.lean) now connects this comparison to the physical graphs in the original statement. The separate [exhaustive calculation](../dec11-six-terminal/README.md) establishes that no other topology does better.

## Outages with a common cause

If incident records give the probability $u_j$ of losing exactly $j$ links and all sets of that size are equally likely, compare **$7u_4+10u_5$** with **$5u_6$**. Design A is better when the first quantity is larger. Design B is better when it is smaller. The other incident frequencies cancel, including the probability of no outage. This rule allows correlated failures and does require uniform outage locations conditional on outage size.

| Number of failed links | Possible failed sets | Connected in A | Connected in B |
|---:|---:|---:|---:|
| 4 | 330 | 310 | 309 |
| 5 | 462 | 370 | 368 |
| 6 | 462 | 224 | 225 |

Each count difference is divided by the number of possible sets at that outage size and multiplied by its incident probability. The difference in total availability is exactly $(7u_4+10u_5-5u_6)/2310$. This comparison holds between A and B even when another topology ties them at the particular failure law. [Exchangeable-outage theorem](OutageLaw.lean)

## All ten contraction profiles

The [coefficient proof](TemplateProfiles.lean) verifies the full seven-entry deletion profile for each of the ten candidate designs between one and nine sites, including the two six-site candidates. The [physical-network formula](SmallPolynomial.lean) uses the particular certified lengths and endpoints of those networks. Run `bash check_module.sh OutageLaw` with the sibling six-terminal research folder present, or run `python replay_templates.py` for an independent direct traversal of physical outage sets.
