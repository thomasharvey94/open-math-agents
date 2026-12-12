# Battery planning under uncertain loads

[Open the offline planner](battery.html) · [Replay a UK office](battery.html#office) · [Read the historical comparison](sanctuary.md)

This tool helps a facilities team compare three decisions.

* How small a grid import limit can the existing battery guarantee?
* Would buying more capacity help, or would changing the starting charge be enough?
* Does the result depend on knowing demand before choosing battery power?

Open battery.html in a current browser after downloading it. No installation or network connection is needed. Edit the example or load JSON or CSV. The calculation uses exact integer arithmetic on decimal values after browser input parsing. The Python tools below work with exact fractions and can generate Lean certificates.

## Try it

**Four-hour forecast.** One-hour loads are 4, 10, 2 and 8 kW. Each may be off by up to 1 kW. A 2 kWh battery starts and ends at 1 kWh with 4 kW charge and discharge limits.

| Model | Known central loads | Any load in the ranges |
| --- | ---: | ---: |
| Ideal storage | 8.00 kW | 9.00 kW |
| 90% charge and 90% discharge efficiencies | 8.20 kW | 9.20 kW |

For an 8 kW target with those losses and uncertainty, the exact minimum capacity is $10/3$ kWh. At that capacity the allowed starting interval is $[19/30,20/9]$ kWh. On a 0.01 kWh grid the calculator proposes 3.34 kWh starting at 0.64–2.22 kWh. A 7 kW cap cannot restore the starting charge on every path, however large the battery.

[CapacityExample.lean](CapacityExample.lean) verifies both limits. [Example.lean](Example.lean) also proves that an ideal battery flattening the known demand to a constant 6 kW needs at least 4 kWh capacity and 4 kW in each direction. With those minimum ratings it must start at 2 kWh.

**UK office.** Choose the measured-data example. On 25 June 2015 the highest half-hourly import was 218.56 kW. With the hypothetical equipment, the simulation gives 209.09 kW from a half-full start and 199.10 kW from a full start. Both exceed the 190 kW target because readings exceeded the assumed forecast. Turn on **Set power in advance** to see the effect of removing current-load information.

## Assumptions

One store has usable capacity $B$, starting and ending energy $x$, maximum charging power $C$ and maximum discharge power $D$. A signed grid-side command $p$ is positive when delivering energy. Demand $d$ gives grid import $d-p$ between zero and a cap $P$. For duration $h_i$ and efficiencies $\eta_c,\eta_d$, stored energy decreases by

$$
f_i(p) =
\begin{cases}
p h_i \eta_c & p\le0,\\
p h_i / \eta_d & p>0.
\end{cases}
$$

The model uses interval averages, constant efficiencies, no idle losses and a single signed command per slot. Usable capacity excludes any unavailable reserve. The default responsive policy sees the current interval demand before choosing its action. It must still handle every possible future demand in the specified ranges. If that information is unavailable, try the fixed schedule. A real device may have partial information, measurement delay, ramp limits, thermal constraints, conversion losses that vary with load, and reserve obligations. This planner cannot certify instantaneous connection limits or field savings.

## Running the exact tools

Use Python 3.10 or later in this directory. The core scripts require only the standard library.

~~~sh
python -B dispatch.py losses.json
python -B capacity.py losses.json 8
python -B battery.py day.json
python -B sanctuary.py
python -B -m unittest test_dispatch test_capacity test_guard
~~~

[losses.json](losses.json) shows the format. Capacity and initial energy are in kWh. Charge and discharge limits, demand, low and high are in kW. Hours is a list of positive durations. Efficiencies are fractions in $(0,1]$. The browser uses percentages for these fields. If omitted, durations and efficiencies default to one and each missing bound defaults to demand. Python accepts decimal numbers or quoted fractions. Browser JSON import expects numbers. The older [battery.py](battery.py) is restricted to ideal one-hour slots.

The CLI reports the best cap and one policy on the nominal path, including energy lost. It also gives a vector of commands that can be set in advance. The sizing tool capacity.py assumes responsive control and varies the installed capacity and starting charge. For a fixed schedule the target must also cover the widest forecast range. The result identifies the minimum design, the usable range for the current battery, and whether the present settings work. Boundary numbers in its witness start at zero. Slot numbers in failure diagnostics start at one.

[The historical study](sanctuary.md) describes the measured source, filtering, assumptions, held-out period and replay. The data component contains public sector information licensed under the [Open Government Licence v3.0](https://www.nationalarchives.gov.uk/doc/open-government-licence/version/3/).

## Method and proofs

### Responsive peak

Let the next viable stored-energy interval be $[L,U]$, starting from $[x,x]$ at the terminal boundary. For a current forecast $[l_i,u_i]$, propagate backwards to

$$
\left[\max(0,L+f_i(\max(-C,u_i-P))),\quad
      \min(B,U+f_i(\min(D,l_i)))\right].
$$

A slot with $u_i-P>D$, an empty interval or an excluded starting charge rules out that cap. [Efficiency.lean](Efficiency.lean) proves both directions of this viability test and an explicit causal action. [EfficiencyBound.lean](EfficiencyBound.lean) proves lower bounds from rate limits and energy requirements. At any failed candidate, an active affine lower bound on required stored energy gives a strictly higher necessary peak. There are finitely many such bounds for a finite input. The exact solver advances until the bound is feasible.

### Capacity for a specified cap

Write $a_i=f_i(\max(-C,u_i-P))$ and $b_i=f_i(\min(D,l_i))$. Working backwards from zero at the end, compute

$$
A_i=\max(0,A_{i+1}+a_i),\qquad
S_i=S_{i+1}+a_i,\qquad
T_i=T_{i+1}+b_i .
$$

The viable endpoints have formulas $\max(A_i,x+S_i)$ and $\min(B,x+T_i)$ because $b_i\ge0$. Every suffix must satisfy $S_i\le T_i$, and closing the cycle requires $S_0\le0$. If those checks and the power constraints hold, define

$$
K=\max(A_0,\max_i(A_i-T_i)),\quad
R=\max_i S_i,\quad M=\max_i A_i .
$$

Include the terminal boundary in all maxima. Then $B\ge M$ and $K\le x\le B-R$ are necessary and sufficient. The least capacity is $\max(M,K+R)$. This is a single backward pass. [Capacity.lean](Capacity.lean) formalizes the whole design region.

### Timing and unexpected loads

[AdvanceNotice.lean](AdvanceNotice.lean) proves that the optimal peak for a fixed power schedule is the larger of the responsive optimum and the widest forecast interval when exports are prohibited. The extra bound is necessary because the same command has to work at both endpoints. Once the bound holds, the backward plan's action at the low endpoint also works at the high endpoint, with the same next stored energy. Repeat that choice to obtain one fixed vector.

If each lower bound is zero, [FullStart.lean](FullStart.lean) proves that a full start attains the best responsive cap possible for the given capacity. [ForecastGuard.lean](ForecastGuard.lean) allows errors above the high forecast while preserving the equipment constraints and terminal charge. In each slot, excess grid import above the cap is at most that slot's positive forecast error. [guard.py](guard.py) implements the replay.

### Other results

[Storage.lean](Storage.lean), [GridCap.lean](GridCap.lean) and [Optimality.lean](Optimality.lean) cover ideal cyclic storage, known import bands, flat profiles and certificates of minimum squared imports. [Robust.lean](Robust.lean) and [PeakBound.lean](PeakBound.lean) give the one-hour lossless version of the robust calculation.

These are independent extensions of the cumulative-flow identity in [Left to Solve's storage statement](https://lefttosolve.com/p/arxiv-2611.18946), drawn from [Section II-B of the paper](https://arxiv.org/abs/2611.18946). The original statement was already addressed by [PR 204038](https://github.com/lefttosolve2/open-math-agents/pull/204038). This work makes no claim about the paper's network-scale heuristic accuracy.

## Checking the Lean results

Use Lean 4.33.1 and the Mathlib revision pinned by lakefile.toml. With elan, Python 3 and Bash installed, run the following from this directory. The first two commands obtain the dependencies when needed.

~~~sh
lake update
lake exe cache get
bash check_module.sh
~~~

For a new example, use a fresh filename. If using an existing compatible Mathlib project, set MATHLIB_PROJECT to its absolute path.

~~~sh
python -B dispatch.py losses.json --lean MyCase.lean
bash check_module.sh MyCase
~~~

The generated file states the optimum for its specific numeric inputs. Lean checks a necessary lower bound and feasibility at that bound. Recheck every newly generated file. Large inputs can take substantial compilation time. The generator, browser and source data import are outside the Lean proof.

The tests cover exact enumeration of affine bounds on 120 random short horizons, 11,200 small sizing cases, 300 randomized sizing problems and 27,280 dispatches with possible forecast errors. With Node installed the Python tests also run [test_demo.js](test_demo.js), comparing browser calculations with Python. The optional [layout test](test_layout.js) uses Playwright for Node. With Playwright and Chromium installed, run it using the command below.

~~~sh
node test_layout.js
~~~
