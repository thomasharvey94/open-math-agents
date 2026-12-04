# Scheduling loads with interval forecasts

A dispatcher assigns each load to one of two groups and wants the difference in total load, divided by the number of loads, to stay near a target. This supplement to [the load-to-slot assignment problem](https://lefttosolve.com/p/mo-419714) gives an exact guarantee when the dispatcher knows a range for each load.

Write each range as its midpoint plus or minus a radius. Assume every combination of values inside the ranges is possible. Each load has weight +1 or −1 according to its group. For any fixed schedule,

**worst possible absolute error = absolute error at the midpoints + average radius.**

Each load can move the signed difference by at most its radius before normalization. The bound is attained by choosing each load's endpoint so that all deviations push the signed difference away from the target. The average radius is the same for every schedule, so optimizing the midpoint estimates also optimizes the worst case. A schedule that is within a given tolerance of optimal at the midpoints retains that tolerance.

## Four deliveries

Suppose four load estimates are 5 ± 1, 6 ± ½, 8 ± 1½ and 9 ± 1. Assign the first and last to one group and the middle two to the other. Each group totals 14 at the midpoints. The average radius is 1. The possible loads 6, 5½, 6½ and 10 put totals of 16 and 12 in the two groups, attaining a normalized difference of 1.

The assumption about joint errors matters. If every forecast has the same additive bias, the two groups of two receive equal total shifts and their difference stays zero.

## When several loads share a forecast

Suppose each load uses one forecast source. Its realized load equals its midpoint plus its sensitivity times its source's forecast error. Each source's error lies between −1 and 1, and any combination across sources is possible. For each source add the sensitivities of its loads in the positive group and subtract those of its loads in the negative group. The exact worst-case error equals the midpoint error plus the sum of the absolute values of those source totals, divided by the number of loads. The choice of schedule now affects the uncertainty term because forecast errors from the same source can cancel.

For example, take four loads of **8, 12, 9 and 11**. The first pair shares one forecast and the second pair shares another. Both forecasts can be off by one unit in either direction and every load has unit sensitivity. Assigning 8 and 12 together balances the midpoint totals at 20 each, but opposite errors in the two forecasts yield a worst normalized difference of **1**. Assigning 8 and 11 together gives totals of 19 and 21. Each group now draws one load from each forecast, so the normalized difference stays at **½** for every realization. This second schedule minimizes worst-case error, and every schedule that balances the midpoints exactly has twice that worst-case error.

## Reproduce

The [independent-interval proof](RobustSlots.lean) and the [shared-forecast proof](GroupedForecasts.lean) use Lean 4.33.1 and the Mathlib version pinned by the [project environment](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). In that environment, run `lake env lean RobustSlots.lean` and `lake env lean GroupedForecasts.lean`.

Run `python check_intervals.py` with Python 3 to reproduce the [independent exact-arithmetic check](check_intervals.py). It enumerates every assignment and every combination of interval endpoints for 105 small instances, for 65,532 comparisons. It also checks ties between optimal schedules and the four-delivery example.

The same script checks all assignments and endpoint shocks for 140 instances with shared forecasts, for a further 7,620 comparisons. The examples are synthetic.
