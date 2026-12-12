# Where could a river survey miss a peak?

Open [TransectPlanner.html](TransectPlanner.html) locally in a modern browser. The planner works offline. It shows one field that attains the largest peak compatible with the data, highlights every position where the threshold could be reached, and compares follow-up checks. All values and locations are fictional.

A monitoring team could use the result to decide whether to recover a missing movement log, where to resample, and how much to spend if a reading can be lost. A compatible peak is a possibility. It gives no probability that a peak occurred. The example has no clinical or regulatory interpretation.

This project takes inspiration from [Meera Pai's paper on mobile sensing with unknown sample locations](https://arxiv.org/abs/2311.02464). Pai studies learning distributions. The work here addresses a separate deterministic decision about one survey. It is an independent extension and carries no claim of solving the original Left to Solve entry.

## Try three decisions

### 1. Recover a movement log

The seven readings on a 12 km route allow at most one failed cap. The spatial signal can change by at most one fluorescence unit (FU) per kilometre. The question is whether the field could reach **6 FU or higher**.

| Information available | Highest compatible signal | Consequence |
| --- | ---: | --- |
| Position windows and order | 6.25 FU | A peak of 6 remains possible |
| Also verified steps of 1.5 to 2.5 km | 5.75 FU | Every profile is strictly below 6 |

Use the **Movement log** controls to compare the cases. Under **Missing**, a threshold peak could lie at km 0, anywhere from 4 to 4.5, at km 6, anywhere from 7.5 to 8, or at km 12. The three isolated positions matter.

With fixed conditions, suppose a trusted follow-up at an exact position would provide an upper bound of 3 FU. Of the available stops at 0, 3, 6, 9 and 12 km, only km 6 reduces the worst case immediately. Checking km 6, then 0, then 12 gives successive bounds of **6.25 → 6 → 6 → 5.5 FU**. The reading at km 0 helps even though the headline bound stays at 6. No two stops anywhere suffice. The three possible peaks at km 0, 6 and 12 need checks at distances strictly below 3 km, so no single check can cover two of them.

### 2. Test how quickly the readings lose value

Expand **Account for changes over time** and press **Load timed example**. The movement log is available. Seven samples were taken every half hour from four hours before the target time up to one hour before it. A time-variation allowance of exactly **1/12 FU per hour** is the first rate at which a peak of 6 becomes possible.

At 0.08 FU per hour the upper bound is 5.99 FU. At 0.10 FU per hour it is 6.05 FU, and all compatible threshold positions lie between km 4.15 and 4.75. The costed menu then needs just two checks, Upper bridge and Midpoint pier, at a total cost of 11 units if one follow-up may fail. Those checks assume a one-hour offset and the stated caps. The model requires an external rate bound. These seven readings do not establish one.

### 3. Price redundancy

Restore the fixed-field example with the movement log missing. Open **Compare costs with uncertain locations and lost follow-ups**. This section starts from the original seven readings and uses a separate menu of ten offers in [river.json](river.json). Each offer specifies a location window, cap and cost. The original one-fault allowance remains in force.

| Additional follow-ups that may fail | Minimum spend | Checks in one optimal plan |
| ---: | ---: | ---: |
| 0 | 14 | 3 |
| 1 | 31 | 6 |
| 2 | 50 | 9 |
| 3 or more | Infeasible | Even buying all ten leaves km 0 exposed |

For one loss, buy West pier, West path, Midpoint pier, Lower bridge, East landing and East pier. To see why 31 is least, assign weights 6, 1, 4, 1 and 5 to km 0, 4, 6, 7.5 and 12. Each position needs two checks, giving a total demand of 34. For every offer, the sum of the weights it blocks is at most its fee, with two exceptions. The West pier can contribute 2 more than its fee, and the East pier can contribute 1 more. Even allowing both advantages, any successful plan costs at least 34 − 2 − 1 = 31. [The saved certificate](river-plan.json) contains these weights.

Every plan is conditional on the successful checks returning upper bounds at or below their listed caps. A larger reading requires updating the analysis. Prices are additive. Shared costs, travel, changing access, and adaptive rerouting are outside the example.

## What the model assumes

- Each valid reading is an upper bound on a nonnegative field. Include calibration and measurement uncertainty in that bound. Lower bounds and exact observed values would impose extra constraints.
- Samples follow an ordered one-dimensional route. Original position windows and consecutive movement limits must hold even when a reading fails. Follow-up positions may vary independently inside their windows.
- Supply justified bounds on spatial and temporal variation. Without a spatial bound, a peak between readings can be arbitrarily high. Narrower bounds need external evidence.
- Fault counts apply to individual readings. Several bad caps from one cause consume several units of the budget. Separate budgets apply to original and follow-up readings.
- Give each timestamp as a nonnegative number of hours from the target time. At temporal rate T and offset t the effective bound is the raw cap plus T times t. The transformation is exact for specified offsets with upper caps only. Using conservative upper bounds on all ages may enlarge the set of possibilities.

The browser accepts up to 14 readings, six exact stops, and 16 costed checks. Use at most two decimal places, length up to 10,000 km, spatial and temporal rates up to 100, offsets up to 240 hours, and caps and fees up to 10,000. A sixth value in a costed row overrides the common follow-up time offset. The browser uses scaled integer decisions and displays rounded positions. To reuse the data, choose **Save inputs** in the cost comparison.

## Replay and verification

Use Python 3.10 or newer. The first six commands need only the standard library.

~~~sh
python field_checks.py river.json --verify river-plan.json
python field_checks.py timed-river.json
python drift_threshold.py timed-river.json
python test_transect.py
python test_field_checks.py
python field_checks.py river.json --save another-plan.json
python test_browser_model.py
python check_html.py
~~~

For a browser export, substitute `field-checks.json` as the first argument. The save command creates a new file. The verifier checks the lower bound and the plan directly without repeating the price optimization. An infeasible answer includes a profile and sample positions that survive every available check. The price verifier recomputes possible sites from the original survey, so it shares that part of the solver. In the Python inputs, decimal strings or fraction strings preserve values exactly.

The browser model test uses Node.js. It compares 100 routes with Python, covering 600 peak heights, 100 maps, 100 minimum stop counts, 100 time breakpoints and 400 cost decisions. The browser smoke test uses Playwright with Chrome or Chromium and covers desktop and mobile layouts, editing, invalid inputs and exported files. The Python tests include all 4,096 bipartite graphs with sides of sizes three and four, 360 random threshold tests against a raw difference-constraint solver, 45 follow-up cases and 90 independent exhaustive price comparisons.

For the formal proofs, provide Lean 4.33.1 on PATH and set `MATHLIB_PROJECT` to the absolute path of the matching built Mathlib project. Run from this directory.

~~~sh
bash check_module.sh
~~~

The proofs use standard Lean axioms. The Lean files establish mathematical implications and concrete examples. The Python and browser implementations are independently tested software. They have not been verified as programs in Lean.

## Proof map

| Claim | Lean source |
| --- | --- |
| Feasibility by eliminating unknown positions and constructing a peak | [Transect](Transect.lean), [Conflicts](Conflicts.lean), [OrderedSurvey](OrderedSurvey.lean) |
| Sharp bound with logged movements and equivalence of raw inputs | [PeakBound](PeakBound.lean), [SurveyDemo](SurveyDemo.lean), [SurveyInputs](SurveyInputs.lean) |
| Threshold locations, exact follow-ups and uncertain checks | [SurveySites](SurveySites.lean), [ResilientSites](ResilientSites.lean) |
| Exact stop sequence and the two-stop impossibility proof | [SurveyPlanDemo](SurveyPlanDemo.lean), [PlanCertificate](PlanCertificate.lean) |
| Spatial bands and all four pricing outcomes | [RiverBands](RiverBands.lean), [PriceBound](PriceBound.lean), [RiverOffers](RiverOffers.lean), [RiverProof](RiverProof.lean) |
| Time-varying field reduction and exact rate of 1/12 | [Change](Change.lean), [Critical](Critical.lean), [TimeThreshold](TimeThreshold.lean) |

### Why the finite calculations work

For a candidate peak of height H at x, the smallest admissible spatial profile is the positive part of H minus K times distance from x, where K is the spatial gradient bound. For a profile f at the target time, an admissible extension through time is the positive part of f minus T times elapsed time. These constructions attain the limits used in the cap tests.

[The route solver](transect.py) closes the original position constraints under addition. Write D(i,j) for an upper bound on position j minus position i, with position 0 fixed at the origin. Split the readings at the putative peak. If reading i is to the left and j to the right, the pair can both be valid only if twice H is at most the sum of their caps plus K times D(i,j). Endpoints give analogous one-reading tests. Each failed test needs at least one excluded reading. After removing forced readings, the remaining conflicts form a bipartite graph. The algorithm finds equally sized matchings and vertex covers. A witness or disjoint conflicts then certify each conclusion. The proof also explains sufficiency, including simultaneous realizability of the uncertain positions.

[The site solver](planning.py) restricts the test to a location or interval. A follow-up with position window [a,b] and effective cap u excludes a threshold peak at x precisely when both endpoints are closer than (H − u)/K. The excluded interval is open. With r potential follow-up losses every possible peak location must belong to at least r + 1 such intervals.

[The price solver](field_checks.py) splits the possible locations at the interval endpoints and checks each breakpoint and a point in each gap. Every offer covers consecutive points in this ordered list. An arc jumps forward over its covered points for its price, with capacity one. Zero-cost steps go backwards. Sending r + 1 units of flow enforces r + 1 checks at every point. The solver supplies nonnegative weights to prove a lower bound for all plans. The browser searches every purchase subset separately.

[The time solver](drift_threshold.py) varies T while holding the survey and threshold fixed. Each conflict test changes only when a linear inequality reaches equality. The solver checks these finitely many breakpoints with rational arithmetic.
