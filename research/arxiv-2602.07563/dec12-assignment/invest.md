# Which response improvements are worth buying?

A facilities manager can compare offers for equipment, stock and training before setting a response commitment. The [example](response-times.json) has four simultaneous jobs, six people and up to one unknown absence. After learning who is missing the dispatcher may reassign everyone. Each [offer](options.json) has one nonnegative cost and one or more response times it makes possible. It can improve several assignments for one price. Costs add, all combinations are allowed and existing options are retained. The example uses invented costs and times.

| Deadline | Minimum cost | One optimal purchase |
|---|---:|---|
| 19 minutes or longer | 0 | No purchase |
| 18 minutes | 4 | Charlie scanner |
| 17 minutes | 7 | Scanner and Blair pump kit |
| 16 minutes | 11 | Both above and Dev filter stock |
| 15 minutes or less | Impossible | Only Charlie can cover the filter |

The [Lean example](ReservePurchase.lean) verifies the exact plans, proves no cheaper purchases can work at 16, 17 or 18 minutes, and proves impossibility below 16. [ReserveDemo.lean](ReserveDemo.lean) verifies the original 19-minute guarantee. Run `bash check_module.sh ReservePurchase` with the project and toolchain described in [reserve.md](reserve.md).

## Why 11 is a lower bound

At 16 minutes each of the following groups needs access to at least one extra person.

| Group | Current pool | Price assigned to shortage |
|---|---|---:|
| Pump | Alex | 3 |
| Filter | Charlie | 4 |
| Pump and meter | Alex, Blair | 4 |

Charge each option the prices of all shortages for which it adds someone outside the current pool. For example, the mobile kit lets Fran handle either the pump or meter. It has charges of 3 and 4, within its cost of 8. Every feasible purchase must address each of these shortages. No option is charged above its cost. The prices therefore add to a lower bound of 11. [ReserveCost.lean](ReserveCost.lean) proves this argument for any finite family of shortages. A pool may include extra people if it is still too small.

## Running and verifying

Use Python 3.10 or later. The first command checks a supplied certificate and exports the improved matrix. Open that file in [the offline response planner](coverage.html) to try absences. Use an unused filename for each output.

~~~sh
python upgrade.py response-times.json options.json 1 16 --verify upgrade-certificate.json --matrix-out improved.json
python upgrade.py response-times.json options.json 1 17 --save seventeen.json
python upgrade.py response-times.json options.json 1 17 --verify seventeen.json
python test_upgrade.py
~~~

The solver raises an uncovered group's price until another option is affordable at the assigned prices. If the resulting bound is insufficient it tries each possible first option that crosses a shortage, excluding earlier options in later branches. Such a choice is necessary in every feasible extension. That search may grow exponentially. Use modest option lists. The separate certificate reader checks every necessary branch, all prices, assignment witnesses and costs without rerunning a matching algorithm. Python tests include 1,250 randomized comparisons against exhaustive search, 37 instances requiring branching, 469 infeasible instances, and corrupted reports.

Only enter independently achievable improvements. Shared resources, conflicting offers, uncertain availability of equipment, response times dependent on another purchase and multi-person tasks would require additional constraints.
