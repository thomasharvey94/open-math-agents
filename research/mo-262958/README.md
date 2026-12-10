# Certified destination grouping for rectangular transportation problems

A dispatcher with 100 suppliers and 10,000 receiving sites can merge destinations, solve the smaller transportation problem, and decide from a certificate whether further detail could change the decision. The solver returns a feasible allocation and an exact lower bound at every iteration. The interval width is the most the dispatcher could save by solving the full problem. A zero tolerance gives an optimal allocation after finitely many splits.

Tom Solberg asks for algorithms for a highly rectangular transportation LP. Robert Israel's answer proposed delayed column generation, also recorded in the earlier Left to Solve discussion. Brendan McKay suggested trying the dual LP. Destination aggregation is another classical approach. Balas studied large transportation problems through aggregation in 1965. Zipkin later treated disaggregation and aggregate costs for convex networks. This package gives a finite certificate for arbitrary tariffs, a price-based refinement rule, and two reproducible comparisons. [MathOverflow question and comments](https://mathoverflow.net/q/262958) · [Egon Balas, Operations Research (1965)](https://doi.org/10.1287/opre.13.1.82) · [Paul Zipkin, Networks (1982)](https://doi.org/10.1002/net.3230120203)

## Model and certificate

Supplier $i$ has stock $s_i$, destination $j$ requires $d_j$, and one unit on arc $(i,j)$ costs $c_{ij}$. Stocks and demands are nonnegative and have equal total. Costs may be positive, zero, or negative. Flows in the LP are divisible. Choose a partition of the positive-demand sites. For a group $G$ of mass $D_G$, write $q_j=d_j/D_G$ and $\bar c_{iG}=\sum_{j\in G}q_j c_{ij}$. If the reduced LP assigns $z_{iG}$ units from $i$ to $G$, assigning $x_{ij}=q_jz_{iG}$ meets both original marginals. Its original cost equals the reduced objective $U$ exactly.

Take optimal reduced-LP supply prices $a_i$. At each original destination use $v_j=\min_i(c_{ij}-a_i)$ and retain a minimizing source. Then

$$L=\sum_i s_i a_i+\sum_j d_j v_j\quad\le\quad \mathrm{OPT}\quad\le\quad U.$$

Indeed, multiplying $a_i+v_j\le c_{ij}$ by each nonnegative original shipment and summing gives the left inequality. Stop when $U-L$ meets the budget. For a percentage guarantee with $L>0$, the test $U\le(1+\epsilon)L$ suffices.

Otherwise split each group by its destinations' minimizing sources, breaking ties consistently. If one source wins throughout a group, its reduced tariff less its price equals that group's weighted mean of the $v_j$. This is the minimum reduced tariff less price in that group. If all groups had a common winner, the reduced dual value would therefore equal $L$ and reduced optimality would give $U=L$. Thus every positive-gap round creates at least one additional group. With $N$ positive-demand sites and $g$ initial nonempty groups the algorithm uses at most $N-g+1$ reduced solves. A previous feasible allocation remains feasible in the finer model, so successive upper bounds are nonincreasing. A dense pricing pass reads the original tariffs each round. Arbitrary input tables can require singleton groups.

## How much can aggregation cost before the first solve?

For any feasible full plan let $p_{ij}$ be the fraction of destination $j$ supplied by $i$. Average its quantities inside each group and apply the proportional lift. The exact change in objective is

$$\sum_G\sum_{j\in G} d_j\sum_i p_{ij}(\bar c_{iG}-c_{ij}).$$

The optimal reduced plan costs at most the result of this operation on an optimal full plan. Therefore its excess over the original optimum is at most

$$B=\sum_G\sum_{j\in G}d_j\max_i(\bar c_{iG}-c_{ij}).$$

This takes $O(mN)$ arithmetic operations for $m$ sources. For one group and any given tariffs and destination demands, it is sharp over the choice of supply totals. Assign every destination to a maximizing source and use the induced totals as supplies. The single-group reduced plan is then forced, and the constructed allocation attains $B$ against its lift. The upper bound applied to any full plan proves that the constructed allocation is optimal.

For fixed supplies an optional adjustment $h_i$ gives another bound by subtracting $h_i$ inside each maximum and adding $\sum_i s_i h_i$ outside. The implementation accepts any rational adjustment. A geometric alternative bounds $B$ by

$$\frac12\sum_G D_G\sum_{j,k\in G}q_j q_k\left(\max_i(c_{ik}-c_{ij})-\min_i(c_{ik}-c_{ij})\right).$$

To see this, bound each $\bar c_{iG}-c_{ij}$ by the weighted sum of the separate maxima of $c_{ik}-c_{ij}$ and pair $(j,k)$ with $(k,j)$. All bounds tolerate supplier-specific and destination-specific additive tariff shifts. For the dual certificate the prices can be shifted correspondingly.

## Benchmarks

| Input | Certified result | Reduced arcs solved | Full reference |
|---|---:|---:|---:|
| 100 suppliers × 10,000 destinations, deterministic shared district tariffs | Exact cost 2,143,460 | 93,200 across four rounds, 36,000 in the last | 1,000,000 arcs, same optimal cost |
| 22 weekday bike-inventory restoration scenarios, 10,021 observed trips | All plans within 1%, combined excess 12,182 bike-metres (0.24%) | 48,126 across rounds, 13,241 in the final problems | 25,767 arcs, combined optimum 5,066,639 bike-metres |

The synthetic districts share line-haul charges, individual customers have distinct handling fees, and stock totals come from a known feasible optimal assignment. The solver receives only tariffs, marginals, and initial groups. The benchmark checks its output three ways: a planted exact dual, the cost and both marginals of every expanded shipment, and an independently solved full LP. In the recorded run the reduced solves and certification took 0.631 s and full HiGHS took 105.441 s. Hardware, LP formulation, data structure, and solver affect timings. Each reduced iteration still scans the entire tariff table. [Full benchmark measurements](benchmark-result.json)

The bike comparison uses observed passenger trips to reconstruct a hypothetical restoration decision. Its implementation also solves small integer assignment problems to avoid splitting individual bikes. It refines high-slack areas using a geographic split. On these small problems, counting all refinement rounds gives more optimization arcs than one full solve. [Field study, assumptions, and replay](field/README.md)

## Replay and scope

Python 3.10+, NumPy, SciPy with HiGHS, and NetworkX are sufficient for the solver and synthetic tests. From this directory run:

```bash
python -I test_transport.py
python -I benchmark.py
```

Pass `--skip-full` to omit the independent million-variable LP while retaining the exact optimum and shipment checks. The tests enumerate all feasible integer plans on 60 small random problems and check the aggregation bounds, refinement, exact optima, and large-marginal fallback. Balanced integer-marginal transportation has integral vertices.

`transport.solve(cost,supply,demand,groups=None,tolerance=0)` takes a source-by-destination integer tariff table, integer marginal vectors and optional hashable labels. Each tariff and marginal fits in a signed 64-bit integer, with total mass below $2^{63}$. Rational data may be converted to common integer units. The result exposes exact rational `lower` and `upper`, reduced `group_shipments`, `row_prices`, a per-iteration `history`, and `shipments(demand)` to expand the physical allocation. `aggregation_bound` evaluates the preceding a priori bounds with or without source adjustments.

The solver uses HiGHS to propose reduced shipments. It verifies the integer marginals, solves exact difference constraints for complementary prices, and checks equality of primal and dual values. On failure it uses an integer-cost network simplex after clearing the reduced-tariff denominators. That fallback can involve large least common multiples.

The [Lean statement](statements/mo-262958.lean) and [proof](proofs/mo-262958.lean) verify proportional lifting, conservation, the pointwise and ordered-pair aggregation bounds, attainment, weak duality, and the common-minimizer optimality criterion for finite real-valued tariffs. Symmetrizing the ordered-pair bound gives the displayed oscillation formula. The finite split count and LP implementation are explained and tested above.

Use a built checkout of the project's pinned FormalConjectures environment (Lean 4.33.1). For the official-format verdicts, also provide a problem-library checkout with its `tools/` and `data/` directories:

```bash
bash check.sh /path/to/built/formal-conjectures
bash project_check.sh /path/to/built/formal-conjectures /path/to/problem-library
```

The first command prints the proof's axiom dependencies. The second writes the two checker verdicts in this directory. The official statement file contains the problem library's expected statement placeholder. The submitted solution supplies the independent proof.

## Capacity and shift duration

The [truck-shift study](field/truck-shifts.md) turns the recorded station imbalances into closed, capacity-constrained routes. Its integer certificates determine which modeled eight-hour shifts can finish and when even unlimited truck capacity is insufficient.
