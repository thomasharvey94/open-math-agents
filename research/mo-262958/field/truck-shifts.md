# Can one truck restore the morning bike inventory in eight hours?

On twelve of the 22 April 2024 weekdays in this Jersey City and Hoboken benchmark, **even a truck large enough to carry every bike moved that morning could not finish in eight hours** under the street-distance and service-time assumptions. On those dates, increasing vehicle capacity alone cannot meet the deadline. For the other dates, the saved upper bounds come from actual sequences of station visits with checked integer pickups and deliveries.

## The dispatch question

The [original transportation study](README.md) assigned 4,473 modeled bike transfers from station surpluses to station deficits. A dispatcher also needs a truck, a starting point and time to handle the bikes. This follow-up uses the same 22 weekday demand vectors and two travel tariffs. The truck starts and finishes empty at a hypothetical depot at 40.735° N, 74.050° W. Each surplus station contributes its net arrivals and each deficit station receives its net departures. Split visits are allowed. The ordered visit list determines all loads carried between stations.

The eight-hour benchmark assumes a constant **15 km/h**, **two minutes per service stop**, and **30 seconds per bike at each end of its transfer**. A tour of $D$ metres with $S$ service stops restoring $B$ bikes takes exactly $6D/25+120S+60B$ seconds under this tariff. These are explicit planning inputs. The archive records passenger trips; truck movements, staffing, traffic, station stockouts and service times were not observed. [Trip archive and selection](https://citibikenyc.com/system-data)

The projected tariff uses rounded-up straight-line metres. The street tariff uses the U.S. Census Bureau’s 2024 Hudson County TIGER/Line centreline graph and short station connectors. Source node IDs establish road connectivity at crossings. The data supply a symmetric benchmark without legal one-way directions, turn bans, truck-access rules, or time-varying travel times. Across 3,486 station/depot pairs the median street distance is **22.5% longer**. Independent shortest-path calculations agreed on all 7,056 matrix entries. The aggregate optimal *loaded-bike* distance changes from 5,066,639 to 6,444,467 bike-metres, an increase of **27.19%**. Truck kilometres below additionally account for the order in which stations are served and for empty travel. [Census source](https://www2.census.gov/geo/tiger/TIGER2024/EDGES/tl_2024_34017_edges.zip) · [Station distance matrix](street_matrix.csv) · [Source, attribution and construction details](street_metric.json)

## Which shifts can finish?

Each row covers 22 separate mornings. A feasible verdict has an explicit checked route within eight hours. An infeasible verdict has a mathematical lower bound strictly over eight hours for **every** admissible route. An unresolved verdict has a remaining gap between the two.

| Travel tariff | Truck capacity | Feasible | Infeasible | Unresolved |
|---|---:|---:|---:|---:|
| Projected | 10 bikes | 3 | 19 | 0 |
| Projected | 20 bikes | 10 | 12 | 0 |
| Projected | 30 bikes | 10 | 12 | 0 |
| Street centrelines | 10 bikes | 1 | 21 | 0 |
| Street centrelines | 20 bikes | 3 | 18 | 1 |
| Street centrelines | 30 bikes | 5 | 13 | 4 |

For example, a projected 20-bike tour on April 29 moved 168 bikes in 73 stops over 40,662 m and finished in **7.9441 hours**. The street model rules out an eight-hour 30-bike tour that day. On April 15 a street-model 30-bike tour covers 46,705 m in 70 stops and finishes in **7.997 hours**. Its nominal margin is only **10.8 seconds**, so even a modest travel or handling delay could change that outcome. The daily tables include exact time bounds and the largest uniform multiplier of travel distance that the reported route can tolerate within the eight-hour shift. [Projected daily decisions](projected-shifts.csv) · [Street daily decisions](street-shifts.csv)

## Capacity or a second driver?

**36 bikes is the smallest capacity that lets one truck finish every individually achievable shift in this benchmark.** A 36-bike truck has a checked route on all ten achievable dates. For April 29, a capacity of 35 requires at least 8 h 00 min 33.36 s. The 36-bike schedule takes 7 h 59 min 50.88 s. On April 3 the exact minimum is five. On the remaining twelve dates, even a truck with capacity equal to the morning’s entire bike count is provably too slow. [Fleet-wide capacity witnesses and replay](fleet-capacity.md)

**Two simultaneous 10-bike trucks have checked eight-hour schedules on all 22 dates.** Exactly two are necessary on 21 dates. One suffices on April 3. The April 23 pair moved 155 and 125 bikes in 7 h 59 min 31.20 s and 7 h 59 min 17.04 s respectively. Both peaked at ten bikes. Ten is also the **smallest equal capacity** that covers every date with two eight-hour trucks. On April 23 a nine-bike truck needs at least 16 h 08 min 19.44 s in total. Two feasible nine-bike shifts could be joined at their empty depot and the intervening depot detour removed, yielding a single tour of at most 16 hours at the same capacity. The lower bound rules this out. The 20-bike and 30-bike pairs also fit every date. [Nine-bike lower-bound witness](paired-capacity-floor.json) Requests were matched from pickups to later deliveries and divided between trucks; each truck starts and ends empty at the same depot. The paired replay checks each truck’s load and timing as well as their combined station balances. The model allows simultaneous service without competition for a curb, driver or loading bay. [Paired route witnesses](paired-witnesses.zip) · [Daily vehicle counts](paired-shifts.csv) · [Two-truck replay](two_trucks.py) · [April 23 pair search](pair_search.py)

## How much delay can the paired schedules tolerate?

The tightest 10-bike pair has **10.08 seconds** to spare in the baseline model. The worst 20-bike pair finishes in **6.6252 hours or less**, leaving more than 82 minutes. For the saved 20-bike schedules, every travel and handling duration can increase together by **20.75%** and all 22 shifts will still finish. If only travel changes, all dates fit with up to **48.38%** extra travel time. These bounds hold simultaneously over the 44 individual truck routes.

For a fixed route of $D$ metres, $S$ stops and $H$ individual bike-handling events, the exact operating constraint is $3.6D/v+Ss+Hh\le28800$, with speed $v$ in km/h and times $s,h$ in seconds. The replay checks all 44 inequalities without rerunning a routing solver. For example, at 12 km/h, 150 seconds per stop and 35 seconds per handling event, the saved schedules qualify 11, 18 and 22 dates for capacities 10, 20 and 30 respectively. The independent lower bounds also rule out every possible pair of 10-bike routes on seven dates under those slower rates, leaving four dates unresolved. With 12 km/h travel alone and the baseline service times, the 10-bike pair has 15 feasible, five provably infeasible and two unresolved dates. All 22 saved 20-bike pairs still fit. The lower calculation combines the proved bounds for total travel, number of stops, and travel plus 500 metre-equivalents per stop. The concatenation argument makes these bounds valid for the total work of both drivers. [Parameter replay](service_envelope.py)

## How the lower and upper bounds work

* A proposed schedule is a list of station IDs and signed integer quantities. The separate replay reads the passenger archive, reconstructs the daily imbalances, audits the load before and after every move, verifies return to the depot with zero load, and recomputes distance and time. The construction uses nearest eligible station choices, local order changes and additional search on close cases. A route that exceeds the deadline supplies an upper bound on optimal time.
* A region away from the depot that contains a serviced station must be entered and left. If its net surplus is $b$ and capacity is $Q$, a closed tour crosses its boundary at least $\max(1,\lceil |b|/Q\rceil)$ times in each direction. A collection of nonnegative cut prices therefore gives a distance lower bound when the combined price charged to any arc is at most its tariff.
* A stronger certificate prices both the truck and its load. For directed arc $i\to j$, prices for visits and cut exits plus $V_i-V_j+Q\max(0,W_i-W_j)$ must fit the arc cost. Empty and full loads suffice because the load term is linear. Summing cancels the vehicle potential, balances the load potential against station net pickups, and retains guaranteed visits and cut exits. Charging 500 additional metre-equivalents per nondepot departure represents the two-minute stop. Every reported witness is checked against the entire directed cost matrix with integer arithmetic. The pinned Lean theorem verifies the weak-duality argument under its explicit balance, visit and cut hypotheses. [Lean theorem](TruckDual.lean) · [Cut checker](route_lower.py) · [Coupled checker](route_dual.py)
* Selected close cases use a separate integer-load potential $F(i,l)$. Each direct move between service stops can be charged $F(i,l)-F(j,l)$ plus its cut-exit prices. During a station event the potential moves from $F(i,l)$ to $F(i,l+q)$. A verified service inequality caps that change plus the station reward at 500 metre-equivalents. Across a closed route all state potentials telescope. In the lot-price version, integer dynamic programming finds the least reward for any partition of the station’s net quantity. The checker enumerates every admissible integer load and every admissible service amount, including the empty depot boundary. [Load-state checker](load_states.py)

## Replay

Download the passenger archive linked in the [original study](README.md). From this directory, run the following with Python, NetworkX and the two saved witness archives. Replaying existing witnesses checks integer inequalities and routes. Building new optimizer witnesses also uses NumPy, SciPy and threadpoolctl. The [small-instance test](test_dispatch.py) checks both lower-bound families and the constructed tours against exhaustive search.

~~~sh
python -I dispatch_audit.py /path/to/JC-202404.zip projected-witnesses.zip
python -I dispatch_audit.py /path/to/JC-202404.zip street-witnesses.zip --street-matrix street_matrix.csv
python -I two_trucks.py /path/to/JC-202404.zip street_matrix.csv street-witnesses.zip paired-witnesses.zip --capacity-floor paired-capacity-floor.json
python -I fleet_capacity.py /path/to/JC-202404.zip street_matrix.csv fleet_capacity_witnesses.zip
python -I service_envelope.py /path/to/JC-202404.zip street_matrix.csv paired-witnesses.zip --speed 12 --stop 150 --handling 35 --single-witness street-witnesses.zip
bash check-truck-lean.sh /path/to/pinned-mathlib-project
~~~

Both ZIPs contain one JSON document per date. Each document includes station order, route quantities and lower-bound certificates. The CSV files use units of 1/25 second to keep the deadline comparisons exact. [Projected witnesses](projected-witnesses.zip) · [Street witnesses](street-witnesses.zip) · [Independent replay](dispatch_audit.py) · [Route construction](capacity_routes.py) · [Targeted route search](shift_search.py) · [Street reconstruction](street_metric.py)
