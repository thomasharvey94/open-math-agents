# What a full starting charge changes

[Open the offline replay](battery.html#office) · [Input data](sanctuary.json) · [Exact results](sanctuary-results.json)

Suppose a building manager wants to keep half-hourly imports below **190 kW**. Could a different starting charge avoid buying extra storage?

We tested a hypothetical 200 kWh battery with 100 kW charging and discharging, 90% efficiency in each direction, no grid export and no idle loss. It must finish each day at its starting charge. We used published half-hour readings for Sanctuary Buildings, a UK government office. All battery behavior is simulated.

## The design decision

The forecast allows any load from zero to the largest reading at that time of day in 15 earlier weekdays. The controller observes the current interval load before acting. Under this model, the exact threshold for 190 kW is **1,637/9 kWh of starting energy**, about 181.89 kWh. Any capacity at least as large as that initial charge is sufficient. For this design, adding capacity while keeping the start at 100 kWh cannot deliver 190 kW.

| Starting charge | Guaranteed peak inside the forecast | Highest simulated peak on five later days | Days exceeding the planned peak |
| --- | ---: | ---: | ---: |
| 100 kWh | 198.27 kW | 209.09 kW | 3 of 5 |
| 200 kWh | 188.29 kW | 199.10 kW | 2 of 5 |
| No battery | 218.56 kW | 218.56 kW | 0 of 5 |

The 200 kWh start gives the smallest guaranteed peak over all starting charges. The held-out readings show why that guarantee needs a qualification. **The 190 kW target was still exceeded on 25 June** with a full start. A site with a hard connection limit needs an additional margin or a separate contingency plan.

[SanctuaryDesign.lean](SanctuaryDesign.lean) gives the exact 190 kW design region, the 100 kWh optimum of $74351/375$ kW and the best-over-starts optimum of $17887/95$ kW. The calculator rounds peak limits upward to hundredths. Simulated values in this note are rounded to the nearest hundredth.

### Why a full start helps here

After any history, every remaining load could be zero. With no export, a battery cannot discharge along that continuation. To restore a fixed terminal charge the store must therefore stay at or below that charge throughout. Any feasible strategy can be moved up by a constant, keeping its power commands and grid imports unchanged. This gives a full-start strategy for the same capacity. [FullStart.lean](FullStart.lean) proves the result. Positive lower bounds, export, or a different terminal requirement can change the answer.

### Why power timing matters

These responsive calculations assume the controller can act on the current interval's demand. If it must choose its power in advance, one command must work from zero up to the upper forecast. Discharge would risk exporting at zero demand. The fixed schedule therefore needs **218.56 kW**, exactly the largest forecast. [AdvanceNotice.lean](AdvanceNotice.lean) proves the general formula for arbitrary interval lows and highs. [The numeric proof](SanctuaryDesign.lean) verifies that the minimum fixed cap remains 218.56 kW even when capacity and starting energy can both vary.

## Five weekdays held out

The first 15 weekdays, 1–19 June 2015, set the forecast. We replayed the next complete working week, 22–26 June. We did not use any of these later loads to form the baseline forecast. Each day starts afresh from the selected charge and ends there. The following table uses the 100 kWh start.

| June 2015 | Readings above forecast | Largest miss, kW | Metered peak, kW | Simulated peak, kW | Simulated energy lost, kWh |
| --- | ---: | ---: | ---: | ---: | ---: |
| 22 | 1 | 8.66 | 199.08 | 198.27 | 0.10 |
| 23 | 3 | 5.40 | 208.82 | 203.67 | 0.79 |
| 24 | 6 | 10.82 | 213.16 | 198.54 | 16.80 |
| 25 | 19 | 10.82 | 218.56 | 209.09 | 21.14 |
| 26 | 5 | 21.64 | 207.74 | 198.27 | 7.98 |

The largest individual error occurred on 26 June, when the battery could absorb its effect. On 25 June a smaller error coincided with a binding limit. The **timing** of the miss matters.

The controller clips the observed demand at the forecast high when computing how much stored energy can be released. It then avoids unnecessary discharge below the planned cap. If demand exceeds the high by $e$ kW, that slot's grid import remains at most the planned cap plus $e$. After the action the stored energy is still viable for the remaining slots. The same bound applies again at the next slot, including after earlier misses. [ForecastGuard.lean](ForecastGuard.lean) proves the bound for every nonnegative load sequence.

The replay also includes 5% and 10% padding of all upper forecasts. With a 100 kWh start and 5% padding, the planned peak rose to 208.79 kW and the largest observed excess over the exact planned peak was about 0.04 kW. At 10% padding the cap rose to 219.32 kW and no battery discharge was needed in the five replays. These comparisons illustrate the cost of conservatism. Five days cannot establish a reliable probability of future breaches.

## Reproduction and source

[Department for Education half-hourly data](https://www.data.gov.uk/dataset/fee711fd-b405-4939-8945-5f9189839ad0/education-real-time-energy-consumption) · [June 2015 CSV](https://assets.publishing.service.gov.uk/government/uploads/system/uploads/attachment_data/file/446323/Real_Time_Energy_Data_June_2015.csv) · [Published preview](https://www.data.gov.uk/dataset/fee711fd-b405-4939-8945-5f9189839ad0/education-real-time-energy-consumption/datafile/93933627-fce3-40fc-b0ac-6f42eeedb62e/preview)

Contains public sector information licensed under the [Open Government Licence v3.0](https://www.nationalarchives.gov.uk/doc/open-government-licence/version/3/).

[The derived file](sanctuary-weekdays.csv) contains the first four complete Monday–Friday weeks from the Sanctuary Buildings total grid electricity meter. The CSV labels are retained. Each half-hour kWh value is multiplied by two to obtain average kW. We exclude weekends and the final incomplete week, which includes invalid cells on 30 June. We use the individual readings. The source's daily totals differ from the corresponding interval sums by up to 7.58 kWh across the 20 selected days. The reported forecast central value is the median for each half hour across the 15 training days. The robust calculations use the limits alone.

Run these commands inside the energy folder.

~~~sh
python -B sanctuary.py
python -B -m unittest test_guard
python -B capacity.py sanctuary.json 190
~~~

For a check against the original government file, download the linked CSV as dfe-june.csv and run the following.

~~~sh
python -B sanctuary.py --source dfe-june.csv
~~~

The script checks the source hash, date range, meter, units, interval labels and all included derived readings and reports. The source SHA-256 is d701bf59ebb4cb248fee172636b02e4bfecbf58e8e40a369651ecfdcf299a757. The Lean proofs use the forecast numbers encoded in the proof files. The source parsing, control implementation and historical replay are separately tested calculations. Nothing here measures installed equipment, proves savings, or models instantaneous spikes within a half hour.
