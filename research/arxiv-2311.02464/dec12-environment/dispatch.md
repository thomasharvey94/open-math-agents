# How long can the team wait before setting out?

The [base planner](README.md) prices a set of checks. This extension schedules a fixed set when the field can change while the team travels. It assesses the field at the reference time using the later follow-ups as evidence about that earlier state.

**In the fictional example, visit West path first and launch strictly before minute 9.** At exactly nine minutes, a peak of 6 FU can remain consistent with every successful reading. Visiting West pier first fails even with immediate dispatch.

## The worked example

[walk.json](walk.json) uses the seven original readings, their time offsets and one possible original fault. The movement log is missing. The allowed spatial gradient is 1 FU/km and the allowed temporal rate is 0.08 FU/hour. The six checks cost 31 units in total. They are fixed in advance and one may fail. Every successful check must return its specified cap or lower. If those caps do not hold, the conclusion can change.

The team starts at km 6 and moves at 4 km/h along a straight route. Each check takes six minutes. Travel uses the stated staging locations. Each sample may come from anywhere in its nearby window independently of other samples. The measurement time is the end of service. The model excludes a return trip and other delays.

| Order | Check | Staging point in km | Finish in minutes after launch |
| ---: | --- | ---: | ---: |
| 1 | West path | 2 | 66 |
| 2 | West pier | 0 | 102 |
| 3 | Midpoint pier | 6 | 198 |
| 4 | Lower bridge | 8 | 234 |
| 5 | East landing | 11 | 285 |
| 6 | East pier | 12 | 306 |

The program compares all 720 orders, maximizing the allowable delay and breaking ties by shortest duration. This example also has a short independent optimality argument.

- A peak at km 4.7 is possible before follow-up. Only West path and Midpoint pier can rule it out. Since one can fail, both have to work.
- West path may sample at km 1.8, a distance of 2.9 km from that peak. Its cap is 3 FU. With a gradient bound of 1, this leaves only 0.1 FU of room for temporal change. At 0.08 FU/hour, its reading must finish strictly before 75 minutes from the reference time.
- Going directly from km 6 to km 2 and completing that check already takes 66 minutes. This leaves strictly less than nine minutes to launch. Starting at nine minutes gives equality and fails the strict exclusion test.
- Any trip visiting both ends must travel at least 18 km. At the stated speed and service times, the duration is at least 270 + 36 = 306 minutes. The route above meets both limits.

## If the team misses the deadline

The [contingency search](fallback.py) allows all ten offers from [the original menu](river.json). It uses [the timed route assumptions](walk.json) and substitutes the new completion times for all follow-up offsets. In menu order, staging positions are km 0, 2, 1, 4, 6, 6, 8, 10, 11 and 12. Service takes six minutes per offer. Each check is optional and available once. Adding four cost units to the original 31 buys another **five hours** of allowable start delay.

| Launch delay from the reference time | Minimum cost | First check |
| --- | ---: | --- |
| From 0 to under 9 minutes | 31 | West path |
| From 9 to under 309 minutes | 35 | Midpoint pier |
| From 309 to under 429 minutes | 36 | Midpoint pier |
| From 429 to under 466.5 minutes | 41 | Buoy |
| From 466.5 to under 467.25 minutes | 50 | Buoy |
| 467.25 minutes or more | No feasible route | — |

For the 35-unit route, start at Midpoint pier, then visit West pier, West mooring, Upper bridge, Lower bridge, East landing and East pier. The trip takes 312 minutes. [The saved orders](fallback-plans.json) give a witness for each interval.

To prove the first two price lower bounds, give every prospective check the benefit of travelling straight to it from the start with no intervening stops. The independent minimum-cost coverage solver produces certificates of 31 and 35 at delays of 0 and 9 minutes. No actual route can beat those prices. The two stated routes attain them.

After that the search examines partial orders. At every step it temporarily assigns all remaining offers the earliest possible completion if taken next. A real route can only finish those checks later. If this optimistic coverage fails, all continuations fail too. The search also discards more expensive continuations once a successful route is known. There are no price discounts and waiting can only reduce coverage. A route that works at the left endpoint and fails at the stated right endpoint works throughout the intervening half-open interval. The minimum price cannot drop as launch gets later. These facts justify solving again only at each right endpoint. The last search finds no admissible order even with all remaining checks available.

The price table with travel is a computer-assisted result for these inputs. The Lean certificate covers the fixed six-stop deadline. The Python tests independently check the right-hand boundary of all five successful routes. They use exact fractions even in the final 45-second interval. Real timing uncertainty would call for a margin.

## Reproduce the decision

Run from the same directory as [field_checks.py](field_checks.py) and the other survey files. Only the Python 3.10+ standard library is needed.

~~~sh
python dispatch.py walk.json --verify walk-plan.json
python test_dispatch.py
python fallback.py
~~~

To change the model, copy [the input file](walk.json), edit it and run `python dispatch.py my-walk.json`. Each check needs a staging coordinate `km` and service duration `minutes`. The schedule computes follow-up times, so omit fixed `hours` in the checks. Keep the original reading times in `survey.hours`. All supplied checks are visited. This exact search supports up to eight checks. If a new survey already excludes the threshold, the planner reports that no launch is required.

## Why a finite check suffices

At a candidate peak position x, let K be the spatial gradient bound and T the positive hourly change allowance. For a check with cap u, location range [a,b] and completion time t hours after launch, its remaining allowance in signal units is

$$
s(x) = H-u-Tt-K\max(x-a,b-x).
$$

After a launch delay of d hours, this check rules out the peak exactly when $s(x)>Td$. With r possible losses the $(r+1)$-st largest allowance must be strictly greater than $Td$ at every candidate position. Each allowance is the smaller of two lines of slopes $K$ and $-K$. Between successive crossings the order of all lines is fixed. The minimum therefore occurs at a crossing or a band endpoint, including any isolated positions.

[Dispatch.lean](Dispatch.lean) proves the general time-adjusted coverage condition. [WalkProof.lean](WalkProof.lean) verifies the example's double coverage before minute nine and shows that any schedule needing at least 66 minutes for West path fails at or after minute nine. Its inputs are the stated effective original caps and completion times. The arithmetic of converting travel distances to completion times is checked separately. [Change.lean](Change.lean) justifies the time adjustment under the upper-bound model.

[The tests](test_dispatch.py) use an independent formulation. A window is equivalent to its midpoint with the cap increased by the gradient bound times half the window width. The tests try every permitted failure pattern in this midpoint model for 100 randomized trips, and also check an interior crossing and the exact minute-nine boundary. [The saved schedule](walk-plan.json) is reproducible from the six checks. All distances, times and prices are illustrative.
