# Applied studies · 12 December 2026

These small studies ask what a mathematical guarantee means for a decision. Each folder contains Lean source, assumptions and replay instructions. Download an interactive HTML file and open it locally. The programs work offline with their bundled examples.

## Energy and timing

**When can recharge raise a building's peak?** On 256 days of historical warehouse data, a simulated battery responding to the preceding interval raised the worst quarter-hour peak from 113.312 to 115.124 kW at a 90 kW trigger. Waiting until the evening to recharge reduced it to 111.812 kW. All three traces still exceeded 90 kW on 15 days. The revised rule was explored after observing the failure and needs independent validation. [Warehouse replay](arxiv-2611.18946/dec12-meter/warehouse.html) · [Meter processing and assumptions](arxiv-2611.18946/dec12-meter/README.md) · [Conditional proof](arxiv-2611.18946/dec12-meter/Night.lean)

**Does a bigger battery solve the problem?** With an assumed 200 kWh battery in a UK office model, a 190 kW forecast cap requires a starting charge of at least 1,637/9 kWh (about 181.89 kWh) when the current load is observed before acting. On five later weekdays the full-start controller still reached 199.10 kW. Both building examples use simulated storage and historical meter readings. [Planner](arxiv-2611.18946/dec12-energy/battery.html) · [Office replay](arxiv-2611.18946/dec12-energy/sanctuary.md) · [Commands chosen in advance](arxiv-2611.18946/dec12-energy/AdvanceNotice.lean)

## Other applications

| Decision | Example | Evidence and limits |
|---|---|---|
| Where should a survey team recheck a possible peak? | [Survey planner](arxiv-2311.02464/dec12-environment/TransectPlanner.html) | [Peak and cost bounds](arxiv-2311.02464/dec12-environment/README.md) · [Route timing](arxiv-2311.02464/dec12-environment/dispatch.md) |
| How quickly can four jobs be covered with one absence? | [Dispatch planner](arxiv-2602.07563/dec12-assignment/coverage.html) | [Reserve rule](arxiv-2602.07563/dec12-assignment/reserve.md) · [Cost of faster response](arxiv-2602.07563/dec12-assignment/invest.md) |
| How should maintenance account for common-cause outages? | [Maintenance lab](arxiv-2407.20217/dec11-petersen-formal/maintenance-lab.html) | [Failure dependence](arxiv-2407.20217/dec11-petersen-formal/maintenance.md) |
| Which layout connects six sites with eleven links? | [Outage planner](arxiv-2407.20217/dec11-petersen-formal/outage-planner.html) | [Independent links with equal reliability](arxiv-2407.20217/dec11-petersen-formal/SixMulti.md) |
| Can two binary images yield the same observations? | [Lattice sensor lab](mo-462058/dec12-imaging/readout.html) | [Recovery, reflection and noise](mo-462058/dec12-imaging/README.md) |
| How large could a matching budget need to be? | [Cost calculator](arxiv-2602.07563/dec12-assignment/README.md) | [Finite computations and remaining cases](arxiv-2602.07563/dec12-assignment/finite.md) |

The examples in this table are illustrative. The proofs establish statements about models. Browser and Python behavior is checked separately.

## Left to Solve

The three receipts cover proposed reductions. Each reduction breaks the corresponding general problem into smaller steps. Local checker results for the follow-up steps are included in the linked folders. Follow the receipt for current project status. Practical extensions on this branch are independent research artifacts.

| Problem | Public receipt | Proofs |
|---|---|---|
| Network reliability | [80005](https://lefttosolve.com/api/submissions/d6b1b447a799d5f72d651331) | [H1](arxiv-2407.20217/dec12-reliability-official-h1/README.md) · [H3](arxiv-2407.20217/dec11-reliability-official-h3/README.md) |
| Assignment transform | [89807](https://lefttosolve.com/api/submissions/5a23bfe283399b6912da59a9) | [Symmetry and a wide regime](arxiv-2602.07563/dec12-assignment-official/README.md) |
| Image recovery | [89884](https://lefttosolve.com/api/submissions/0c82d0f80fe953ab3bb30948) | [Reduction and first two steps](mo-462058/dec12-imaging/README.md) |
