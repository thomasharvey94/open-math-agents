# Can battery recharge create a higher peak?

Open [warehouse.html](warehouse.html) offline. The first view is 15 June 2017. During the quarter-hour beginning at 12:30 UTC the warehouse import averaged 105 kW. A controller acting on the previous reading of 79.876 kW started charging at 10.124 kW under a 90 kW trigger. Import reached 115.124 kW, higher than the day's original maximum of 113.312 kW.

**Planning implication.** Before buying storage to manage a peak, check how soon the controller receives meter data and whether replenishment can coincide with a second spike. Run the test at the actual billing interval. The observed timing effect is large enough here to change the sign of the benefit. A trigger alone gives no hard limit.

## Data and assumptions

Open Power System Data. 2020. [Data Package Household Data, version 2020-04-15](https://data.open-power-system-data.org/household_data/2020-04-15/). Primary source CoSSMic. The site lists the data under Creative Commons Attribution International. This study uses a derived extract of the industrial warehouse meter in southern Germany, column DE_KN_industrial1_grid_import, [15-minute source](https://data.open-power-system-data.org/household_data/2020-04-15/household_data_15min_singleindex.csv). Source and publication have no implied affiliation with this analysis.

[extract.py](extract.py) checks the source SHA-256 and takes differences between consecutive cumulative readings, labeling the resulting intervals by the later UTC row. The [source processing notebook](https://raw.githubusercontent.com/isc-konstanz/household_data/2020-04-15/processing.ipynb) takes the last cumulative reading in each left-labeled bin. The first increment therefore needs the preceding day's final bin. Labels identify nominal quarter-hours, subject to the timing of the last underlying sample. It keeps complete 2017 UTC days with all 97 boundaries, no negative differences and no interpolation flag for this meter at any boundary. The resulting [warehouse.csv](warehouse.csv) contains 284 days from 1 January through 11 October. Values are integer Wh per quarter hour. Dividing by 250 gives average kW. These are processed data and the absence of a flag is no guarantee against all measurement artifacts.

Assume a hypothetical additional 30 kWh battery, 15 kWh at both UTC midnight boundaries, 20 kW charging and discharging, 90% efficiency each way. Every day is independent for the perfect-foresight calculation. All comparisons with historical information use the last 256 days, 29 January through 11 October. We take recorded imports as residual demand. There is no model of local generation, other controls, within-interval peaks, ramping, standby loss, tariffs or degradation. Simulated changes are not measured savings. All power limits refer to quarter-hour averages unless specified otherwise.

## Which information is available?

| Method on 256 days | Highest grid kW | Days over planned limit | Energy loss kWh |
|---|---:|---:|---:|
| Recorded import | 113.312 | n/a | n/a |
| Entire schedule committed in advance | 113.312 | 76 | 1,135.51 |
| See current average, clip to forecast | 106.564 | 69 | 42.10 |
| See current average, use spare discharge | 106.564 | 29 | 84.06 |
| Last reading, 90 kW trigger | 115.124 | 15 | 22.98 |
| Last reading, 90 kW trigger with deferred recharge | 111.812 | 15 | 20.70 |

The first three simulated rows use different daily limits. The historical minimum in the fixed schedule can be positive. The two responsive schedules instead admit zero load, so [the terminal constraint](../dec12-energy/FullStart.lean) prevents storing more than the starting 15 kWh. The comparison changes both the information available and the uncertainty assumptions. The last two use a fixed trigger, exceeded on 15 days in the original readings too. These methods do not optimize the same objective. Counts of days over a limit alone do not rank them.

* [ahead.py](ahead.py) chooses all commands before the day starts, using the previous 28 days' minimum and maximum at each time. It enforces a zero grid floor across that band. Four observations below forecast would have caused reverse flow totaling 0.904 kWh. Equipment or contracts forbidding export would need an additional control. This simulation reports those events without silently changing the schedule.
* [rolling.py](rolling.py) uses the same historical upper values and zero lower values. Both controls assume the **current** quarter-hour average is already known before acting, an optimistic assumption with a delayed meter. One clips the observed value to the upper forecast. The other uses extra discharge up to the largest amount compatible with keeping every in-band continuation viable. Forecast errors exceeded the upper bounds on 177 days. With spare discharge the worst limit miss was still 19.64 kW.
* [lag.py](lag.py) chooses a setpoint before observing the current average, using only the previous interval's residual demand and stored energy. Recovering this demand from a controlled grid meter requires synchronized telemetry of the battery's previous signed power. A meter reading alone would describe a different policy. It starts half full and never charges above that level. Immediate control uses the previous average minus the trigger, clipped for equipment, available energy and the need to restore charge. Deferred control permits only discharge before 20:00 UTC, then replenishes evenly over four hours. No export occurred on the sample at any of the five settings. The rule does not guarantee this on other inputs. The evening window was explored after seeing the rebound, so it needs separate validation before operational use.

### A check for deferred recharge

[The proof](Night.lean) applies if the previous day's final reading is at most the trigger and daytime discharge requires an earlier trigger crossing. If no crossing occurs there is nothing to replenish. Otherwise the original maximum already exceeds the trigger. The largest possible evening charging power is 15 / (4 × 0.9) = 4.167 kW rounded up. The measured evening maximum was 81.376 kW. Even adding this charging power stays below 90 kW. Thus neither daytime discharge nor evening recharge increases that day's maximum. This is conditional on the evening envelope and controller assumptions.

[NightRecords.lean](NightRecords.lean) checks the 256 previous last readings and all 4,096 evening values against those bounds in integer Wh. [records.py](records.py) regenerates the Lean inputs. The input extraction, unit conversions, implementation and correspondence to the model remain outside the kernel.

## What if the load were known in advance?

[replay.py](replay.py) solves a different problem on all 284 days. With perfect foresight and a separate optimal limit each day, the largest peak drops from 113.312 to 93.312 kW. The median daily reduction is 18.23 kW. A 10% interval on either side of each measured value gives a maximum planned cap of 104.6432 kW. These bands are a sensitivity test constructed from the answers. They are not prospective forecasts. Replacing the 96 measurements by 24 hourly averages gives a lower optimal cap on all 284 days.

Two controls meet the same perfect-foresight limits. Compared with choosing the lowest viable charge after each step, moving just enough to stay viable reduces total absolute change in stored energy from 27,937.61 to 20,718.69 kWh across the 284 days. The improvement is strict on 249 days. Conversion losses fall from 2,948.97 to 2,186.97 kWh. This benchmark compares two simulated policies, not the warehouse's existing control.

[Gentle.lean](Gentle.lean) proves the closest feasible next charge preserves viability and minimizes total absolute movement on each admissible path against every alternative retaining robust viability. The one-step inequality charges movement plus the distance to the competing next state against the previous distance plus the competitor's movement. Summing cancels intermediate distances. At equal initial and final energy the charged and discharged internal amounts are both half the movement. With constant efficiencies this minimizes conversion losses. The theorem concerns this simplified physical model, with no switching, aging or standby cost.

[DayAhead.lean](DayAhead.lean) separately proves the fixed-command feasibility test. Replace each forecast interval by its upper endpoint and raise its grid floor by the forecast width. Then the existing backward test applies. The extra instantaneous constraint for a zero floor is that the cap must cover the forecast width. [The energy project](../dec12-energy/README.md) gives the underlying viability and sizing algorithms.

### Why averaging can hide a constraint

In the historical replay, 28 May gives the largest discrepancy. The lowest attainable quarter-hour peak was 87.124 kW. With hourly averages the calculated optimum was about 65.8144 kW. The median gap was 0.6112 kW, and 11 days had a gap of at least 10 kW. [aggregate.py](aggregate.py) also constructs a legal hourly schedule from each quarter-hour dispatch, checking 6,816 blocks.

[Aggregate.lean](Aggregate.lean) proves the underlying block inequality. Assume a known load profile, nonnegative demands, constant efficiencies and the same charge, discharge and import bounds in every subinterval. Replace the subinterval demands by their duration-weighted mean. Choose one coarser command that removes exactly the same net energy from the battery over the block. The draw function is increasing and convex, so the replacement command is at least the average original command. It remains within the equipment limits. Also each original draw is bounded above by what discharging at that subinterval's entire demand would draw. This ensures the replacement cannot cause export at the averaged demand.

The new import is therefore between zero and the old cap. Since each block preserves both endpoint charges and the constant command moves monotonically between them, concatenating blocks preserves the energy limits and terminal charge. In this model a coarser known-load optimum cannot exceed the finer one. There is no reverse guarantee that a plan obtained from averages works on finer measurements. The argument concerns a known profile and does not grant a controller access to future observations.

## Reproduce the results

Keep the sibling dec12-energy directory. Use Python 3.10 or later. The primary replay uses the standard library and rational arithmetic. The optional HiGHS linear-program comparison requires SciPy. The web test needs Chrome and Python Playwright.

~~~sh
python replay.py --workers 4 --verify
python rolling.py --verify
python ahead.py --verify
python lag.py --verify
python records.py --verify
python build_html.py --verify
python aggregate.py
python crosscheck.py
python test_web.py
bash check_module.sh Gentle DayAhead Night NightRecords Aggregate
~~~

Set MATHLIB_PROJECT to the pinned Mathlib checkout. The direct LP checks use boundary energies as variables and both supporting lines of the charge/discharge function as constraints. An auxiliary absolute-change variable per interval gives the movement optimum at fixed peak. All 824 LP comparisons passed within 0.000001. Desktop and mobile checks compared the chart's 245,760 simulated grid values with exact Python values to within 0.00000001 kW.

The raw download is optional. To regenerate the extract, supply its local path to `python extract.py` and rerun the verification commands. To regenerate output files deliberately, remove the verification flags. The CSV result files store exact fractions. [daily.csv](daily.csv) and [summary.json](summary.json) contain the perfect-foresight benchmark, [rolling.csv](rolling.csv) and [ahead.csv](ahead.csv) contain historical forecasts, and [lag.csv](lag.csv) contains the delayed-control scenarios.
