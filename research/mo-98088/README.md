# Population-weighted network design

A planner comparing candidate junctions can ask how much a new junction would have to save to justify its fixed cost. This example gives certified answers for six Oregon county population centers under Matteo Mainetti's straight-line tree model. Each edge of length ℓ costs ℓ√(p(1−p)), where p is the share of all people on one side of that edge. This is a construction-cost proxy in normalized length units. Actual travel times, traffic counts, existing rights of way, terrain and monetary construction costs require separate inputs. [Original problem](https://mathoverflow.net/questions/98088/node-weighted-euclidean-steiner-trees)

![Best existing-site tree and best unrestricted tree](oregon-layout.svg)

## What a junction buys

| Additional junctions allowed | Certified minimum, normalized metres (outward rounded) |
|---:|---:|
| 0 | 72,333.861180 to 72,333.861181 |
| 1 | 71,727.812792 to 71,727.812807 |
| 2 | 71,158.170671 to 71,158.170680 |
| 3 | 71,049.359333 to 71,049.359343 |
| 4 | 71,049.359321 to 71,049.359343 |

The best unrestricted layout reduces modeled cost by 1.7758% compared with the best tree using only county centers. A per-junction fee equivalent to 100, 250, 580 or 800 normalized metres selects three, two, one or zero added junctions, respectively. One junction in the four-junction witness is within 0.31 mm of Marion's center. That separation is smaller than the input resolution. These calculations leave open whether the fourth junction yields any strict improvement.

The input freezes six 2020 county populations and their mean centers. A local planar projection uses 79,000 metres per degree of longitude and 111,000 per degree of latitude, then rounds to the nearest metre. Independently perturbing each coordinate vector by less than 25.61 metres preserves the winning full tree topology. Independently perturbing each population by less than 0.0739% also preserves it with the original coordinates. The two tolerances were obtained separately. [Census input](https://www2.census.gov/geo/docs/reference/cenpop2020/county/CenPop2020_Mean_CO41.txt)

## Why the bounds hold

A layout gives an upper bound. For a matching lower bound, assign a vector load to each terminal. The loads sum to zero and their vector sum on either side of every edge cut has norm at most the edge price. Summing the terminal position–load inner products gives a lower bound for every placement of that topology. Integer square roots and rational arithmetic let a reader check each bound without trusting the optimizer.

There are 105 full labelled binary topologies and 1,296 terminal-only trees. A multiway junction can be replaced by several coincident binary junctions. The finite search therefore covers every possible tree in the model. For intermediate junction budgets the checker independently enumerates compatible splits, transfers lower bounds from binary refinements and checks the extra witnesses needed to separate the winning layouts. The general Lean proof establishes existence, finite approximation and lower bounds. Exact line and three-terminal solutions provide independent regression cases. Equal terminal populations recover the square-root cost case of branched central spanning trees. [Lean development](formal/README.md) · [Exact special cases](oracles/README.md) · [Earlier work on branched central spanning trees](https://arxiv.org/abs/2404.06447)

## Reproduce the result

Run these commands in this directory. The three certificate checks use the Python standard library.

```sh
python -S check.py
python -S check_frontier.py
python -S stability.py
```

To generate fresh witnesses, install NumPy and SciPy, then run `python road.py --out oregon-certificate.json` and `python junctions.py`. The exact and independent numerical comparisons in `python oracles/test_oracles.py` also use SymPy. Run `python plot_layout.py` with Matplotlib to rebuild the diagram. The enumeration grows rapidly with the number of terminals.
