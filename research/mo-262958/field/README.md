# Restoring bicycle inventory after a morning peak

Can a bike-share dispatcher combine nearby receiving stations and still certify that the resulting transfers cost at most 1% more than the optimum? On all 22 weekdays of April 2024 in the Jersey City and Hoboken data, adaptive grouping produced an integer transfer plan with this guarantee. Fixed one-kilometre groups met the target on 20 days when checked against the full optimum, but their reduced-solve certificates alone could certify it on none of the 22 days.

## Reconstruction of the planning instances

Download the operator's [April 2024 Jersey City archive](https://s3.amazonaws.com/tripdata/JC-202404-citibike-tripdata.csv.zip). Run `python -I bike_balance.py PATH_TO_ZIP` with NetworkX installed. The [replay program](bike_balance.py) checks the archive SHA-256 before reading it. The operator describes the trip fields in its [system data documentation](https://citibikenyc.com/system-data).

The sample consists of every weekday trip that started and ended between 07:00 inclusive and 10:00 exclusive on the same day, with both station IDs in the JC or HB system and complete endpoint coordinates. There were 10,021 such trips. At each station, net arrivals supply bikes and net departures demand bikes under a policy of restoring the pre-window inventory. This produces 4,473 modeled transfers over 22 separate mornings. The public archive records passenger movements; the resulting redistribution plans are retrospective scenarios. They do not describe actual truck movements or inventory policies.

Each station uses its median observed longitude and latitude from eligible station-to-station records across the month, rounded to microdegrees. The fixed local map converts a degree of longitude into 84,200 metres and latitude into 111,000 metres. The per-bike tariff is the projected straight-line distance rounded up to a whole metre. It supports an auditable comparison of station flows. Real road distances, truck capacities, loading times, station stockouts, and trips crossing the time-window edges would alter an operational dispatch plan.

## Exact comparisons

Each day's full transportation optimum has an integer primal witness and feasible dual prices of exactly the same value. The 22 optima total 5,066,639 bike-metres. Grid origins are fixed at longitude −74°, latitude 40.7°. In each receiving-area group the reduced tariff is demand weighted. After the reduced solve, its integer allotment to each receiving area is assigned to individual stations by a small transportation solve. The theoretical proportional assignment is feasible but may split individual bikes. The local integer solve is always at least as good in total cost.

| Receiving cell width | Reduced supplier-to-group arcs, all dates | Days certified within 1% using reduced prices | Days actually within 1% | Total extra bike-metres above optimum |
|---|---:|---:|---:|---:|
| 500 m | 18,528 | 21 | 22 | 4,606 |
| 1,000 m | 9,924 | 0 | 20 | 26,950 |
| 2,000 m | 4,390 | 0 | 2 | 96,204 |

For a reduced supplier price $a_i$, set $b_j=\min_i(c_{ij}-a_i)$ at every original receiving station. This immediately certifies a full-problem lower bound. The difference between the feasible integer cost and that lower bound is a sum of nonnegative slack terms over actual shipments. Grouping those terms by receiving area identifies where a further split could improve the certificate. Any singleton area's slack is zero by reduced complementary slackness.

Starting from two-kilometre cells, each iteration selects groups responsible for at least two-thirds of the current total slack. It splits each selected group at the median along its longer coordinate axis. The best feasible upper bound and dual lower bound from all iterations remain valid. After at most seven solves per morning, all 22 plans were certified within 1% using the reduced solves and repriced duals. The plans cost a total of 12,182 extra bike-metres, about 0.24% above the full optimum. The final reduced problems contained 13,241 arcs in total, versus 25,767 for one ungrouped solve per day. Counting every refinement round gives 48,126 reduced arcs before the local assignment solves. At this field scale, the extra rounds outweigh the reduction in final problem size on that measure.
