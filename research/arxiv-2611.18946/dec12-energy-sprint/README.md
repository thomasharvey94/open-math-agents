# Should a warehouse change the battery settings before buying capacity?

[Source and meter processing](../dec12-meter/README.md) · [Battery model](../dec12-energy/README.md)

A facilities manager choosing a peak limit can compare starting charge, recharge timing and the amount of reserve to retain against forecast errors. This is a historical simulation. The observed imports came from a warehouse in southern Germany. All storage equipment and control actions are hypothetical.

## A fixed 100 kW limit

On the 256 replay days, the recorded import exceeded 100 kW on eight days. Under the model, an initially full battery with exactly **2,719/450 kWh** of usable energy (about 6.043 kWh rounded up), **13.312 kW** discharge and **20 kW** charge can keep all 24,576 quarter-hour averages at or below 100 kW. The simulated conversion loss is 4.50 kWh in total. The 100 kW target was selected for retrospective illustration.

* On 22 June, the four intervals from 12:15 to 13:15 UTC averaged 101.5, 112.628, 105.684 and 101.94 kW. All require discharge. The excesses sum to 21.752 kW across those four readings. Multiplying by 0.25 hours and dividing by 90% discharge efficiency forces at least 2,719/450 kWh of stored energy.
* On 15 June, the highest interval averaged 113.312 kW. The cap requires at least 13.312 kW of discharge power.
* [sizing.py](sizing.py) checks those bounds against the input, discharges only the required excess, and otherwise recharges as fast as the grid limit permits. It verifies the daily reset to full charge, loss and all state and power limits exactly. It also uses an independent backward feasibility solver on all 256 traces. [Threshold.lean](Threshold.lean) verifies both lower bounds given the listed meter values and energy balance. The two lower bounds and this construction establish the minimum usable capacity and discharge rating for **these traces**, with the charge rating held fixed. [Daily output](sizing.csv).

## A changing daily target

For this comparison the battery has 30 kWh usable energy and 20 kW power each way. Each daily forecast ranges from zero to the largest reading in each slot over the preceding 28 days. The target is the lowest achievable cap for that forecast. Half starts at 15 kWh. Reserve starts at 30 kWh but keeps the same targets as half. Retarget starts at 30 kWh and recalculates the targets to use the extra reserve. Every simulation ends each day with its own starting charge.

| Rule | Start and target | Days over daily target | Intervals over | Worst kW | Loss kWh |
| --- | --- | ---: | ---: | ---: | ---: |
| Minimum charging | Half | 29 | 93 | 106.564 | 84.06 |
| Minimum charging | Reserve | 18 | 50 | 101.064 | 98.44 |
| Minimum charging | Retarget | 24 | 73 | 101.064 | 123.82 |
| Immediate refill | Half | 22 | 64 | 106.564 | 87.83 |
| Immediate refill | Reserve | 11 | 33 | 99.045 | 98.52 |
| Immediate refill | Retarget | 16 | 45 | 95.402 | 125.11 |

Retaining the original targets and recharging promptly produced the fewest days over target. Tightening the targets produced the lowest overall peak but increased losses. Targets differ, so the miss counts alone cannot rank policies. A higher starting charge can even raise an individual peak with minimum charging. The four-slot example in [the tests](test_sprint.py) demonstrates this.

[reserve.csv](reserve.csv) uses the earlier spare-discharge control. [refill.csv](refill.csv) uses prompt recharge. Each includes the target and achieved peak in kW, missed interval count and conversion loss in kWh for each policy and date. Numerical results are stored as exact fractions.

## Why immediate refill can help

The backward solver gives the required reserve after each step. Because zero future demand is possible and export is excluded, stored energy may never rise above the required terminal charge X. Given current charge x, let [a,b] be the allowable stored-energy draw interval, including the grid cap. Let L be the next reserve floor. The immediate rule uses the larger of L, x−b and the smaller of X and x−a. When the cap is attainable this selects the highest feasible next energy.

[Refill.lean](Refill.lean) proves the day passes under this rule if and only if some schedule passes with those same reserve requirements. The reason is that a larger incoming charge can attain at least the next charge of any successful competitor. This relies on b being nonnegative. It does not imply minimum losses or the smallest number of failed slots once a day has already missed its cap. [refill.py](refill.py) checks the success criterion separately by backward interval intersection on every replay. The software and meter extraction are tested separately from the Lean argument.

## Limits and replay

The controller must know the current quarter-hour's average residual demand **before acting**. A delayed meter cannot supply that information. Recovering demand from controlled grid imports would also require synchronized battery telemetry. Efficiencies are 90% each way. Intra-interval spikes, degradation, standby loss, tariffs and capital costs are omitted. Exact historical feasibility does not guarantee future protection or establish cost savings.

Source: Open Power System Data (2020), [Household Data, 2020-04-15](https://data.open-power-system-data.org/household_data/2020-04-15/), CoSSMic warehouse meter, CC BY. We use the [derived input](../dec12-meter/warehouse.csv), 29 January to 11 October 2017, after 28 earlier days. The first sizing calculation uses the same dates for comparability.

Keep dec12-energy and dec12-meter beside this folder. Run from this directory with Python 3.10 or later. Use the pinned Lean environment for the last command.

~~~sh
python -B reserve_start.py --verify
python -B refill.py --verify
python -B sizing.py --verify
python -B test_sprint.py
bash check_module.sh Refill Threshold
~~~
