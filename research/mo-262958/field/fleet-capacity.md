# Can a larger truck finish the eight-hour shift?

**A 36-bike truck is the smallest common capacity that can cover all ten of the 22 dates achievable in one eight-hour shift.** Each of those ten dates has an audited route with a maximum load of at most 36. Of the 13 dates already proved infeasible at 30 bikes under the Hudson County street tariff, 12 remain infeasible at any capacity. The exception is April 29, when 35 bikes are provably insufficient. The quieter April 3 needs exactly five.

| Date | Bikes to move | Proved infeasible | Audited feasible tour | Minimum capacity |
|---|---:|---|---|---:|
| April 3 | 80 | At capacity 4, at least 8 h 2 min 42 s | Capacity 5, 71 stops, 7 h 38 min 28.8 s | 5 |
| April 29 | 168 | At capacity 35, at least 8 h 0 min 33.36 s | Capacity 36, 71 stops, 7 h 59 min 50.88 s | 36 |

These are thresholds for a modeled dispatch shift. The truck starts empty at the hypothetical depot, restores every signed station imbalance with integer pickups and deliveries, and returns empty. Travel uses the symmetric street-centreline tariff at a constant 15 km/h. Service takes 120 seconds per station stop plus a combined 60 seconds per bike moved. The April 29 feasible route has just **9.12 seconds** of model slack. One-way streets, access restrictions, traffic and curb delays would require new inputs.

### Replay

With the original April trip archive, the distributed matrix and witnesses, run this from the field directory:

```sh
python fleet_capacity.py JC-202404.zip street_matrix.csv fleet_capacity_witnesses.zip
```

The replay verifies the archive and matrix hashes, reconstructs all 22 inventories, independently checks the route loads and balances, and rechecks the lower bounds with integer arithmetic. The JSON summary gives capacities and times for each date. Time units are 1/25 second. When the total bike count is already an infeasible capacity, both capacity endpoints are null and the tested capacity is recorded in `infeasible_at`. [All dates](fleet_capacity_results.json) · [Compact witnesses](fleet_capacity_witnesses.zip) · [Verifier](fleet_capacity.py) · [Street-matrix provenance](street_metric.json)

### Why the capacity conclusions follow

A route feasible at capacity Q remains feasible at every larger capacity. If B bikes have to move, the vehicle can never carry more than B under the specified one-direction-per-station restoration rules. A lower bound above eight hours at capacity B therefore covers trucks of every size. The twelve such dates are April 4, 8, 9, 10, 11, 16, 17, 18, 23, 24, 25 and 30.

The service-adjusted integer cost is travel metres plus 500 per station event. Multiplying this by 6 and adding 1,500 per bike yields the elapsed time in 1/25 seconds. Standard witnesses combine cut crossings, capacity-limited transport work, obligatory visits and the vehicle/load dual. The two minimum-capacity decisions additionally use a dual whose vehicle potential depends on the integer load after service.

For a transition from station i with load h to station j serving signed quantity q, the new load is h+q. The verifier charges the decrease in vehicle potential, the served quantity times a station price, a nonnegative visit price, and nonnegative prices of all cuts exited by this arc. Their sum must not exceed the arc's service-adjusted cost. Summing around the closed route cancels the vehicle potentials. Signed service sums to the prescribed station imbalances. Every station requires at least the ceiling of its absolute imbalance divided by capacity in visits. A nonempty proper set of serviced stations excluding the depot must be exited at least once, and at least the ceiling of its absolute net imbalance divided by capacity times. These give a valid lower bound for every route.

The optimization may share a potential among several adjacent loads. Replay independently enumerates **every feasible individual integer load and lot** and computes the common rational scaling that makes all arc inequalities valid. The resulting bound is rounded up because the service-adjusted objective is an integer. The proof uses the stored dual prices; numerical optimizer termination or a reported optimality gap plays no role in acceptance.
