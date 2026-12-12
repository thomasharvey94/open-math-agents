# Maintenance when links share a failure cause

[Open the offline lab after download](maintenance-lab.html) · [Calculator](maintenance_risk.py) · [Example input](maintenance-example.json) · [Absolute bounds](maintenance-results.json) · [Pair comparisons](maintenance-comparisons.json)

A planner can compare windows for planned work when an incident might take out several links. This is the shared risk link group problem described in [RFC 4202 §2.3](https://www.rfc-editor.org/info/rfc4202/). The inputs are upper limits on event probabilities during one work window. The calculation allows any dependence between events, including common causes. It makes no assumption that events occur at their limits.

## Four-site example

Start with four fully interconnected sites. A common duct carries NE and WN. Road works can also affect WN and SW. Assume the probability of losing the duct is at most 30 per 10,000 windows and of a road incident at most 10 per 10,000. Add six link-specific faults, each capped at 1 per 10,000. The limits are illustrative. There is no junction where the diagonals cross.

| Planned removal | Worst probability of losing all-site connectivity | Outages per 10,000 windows at that bound |
|---|---:|---:|
| None | 0.03% | 3 |
| NE | 0.03% | 3 |
| SW | 0.03% | 3 |
| EW | 0.13% | 13 |
| NS | 0.33% | 33 |
| Both diagonals | 0.42% | 42 |

With NS out, a duct fault alone isolates North. With EW out, a road incident alone isolates West. Scheduling the jobs separately removes the exposure of taking both diagonals down together. Comparing the total risk of two separate windows would require a model for their joint outcomes.

Equal worst cases can hide important differences. If NE is out and ES and EW both fail, East is isolated. With SW out instead, East can reach the rest through NE. A second distinguishing outcome loses WN and NS. Assign each of these two outcomes probability 1/10,000 and leave all other windows incident-free. The NE job then loses two more windows per 10,000 than the SW job. This is the largest possible gap in that direction. Subtracting the individual maxima would have given zero.

## Interpreting a certificate

Each output supplies two checks.

1. An example distribution assigns mass to explicit sets of simultaneous incidents. The residual probability goes to the empty set. Every marginal must fit its cap.
2. Nonnegative weights on incidents, plus a base weight, must sum to at least one on every adverse outcome. The base plus the sum of weight times probability cap bounds the loss under every allowed distribution. Matching the first value proves the bound is attainable.

For a comparison, an adverse outcome disconnects the chosen job while the alternative stays connected. A worst-case distribution can concentrate on those outcomes and leave the rest incident-free. This works because both jobs keep the network connected in the absence of faults, and because the supplied probabilities are upper limits. The comparison holds the incident law fixed across plans. It should be used only if the same incidents and limits apply to all jobs.

The [cover and packing proof](RiskCover.lean), [connectivity theorem](RiskNetwork.lean) and [comparison theorem](RiskRegret.lean) apply to arbitrary finite inputs. Lean also checks all six default values in [RiskDemo](RiskDemo.lean), [RiskDemoAlternatives](RiskDemoAlternatives.lean) and [RiskDemoBoth](RiskDemoBoth.lean), and the [NE versus SW gap](RiskDemoPair.lean). The software has separate tests. Its entire implementation has not been formalized.

## Reuse

The browser lab displays a fixed network. Move either shared-event limit between 0 and 40 per 10,000. Select a plan, a comparison and a row of the adverse distribution to see the affected links. All calculations run locally.

Use the Python 3.10+ tool for other networks. Copy the example, edit the named sites, links and plans, and list each event with its affected links and an upper probability such as `"1/1000"`. A link can occur in several events. Every link omitted from all events is perfectly reliable outside planned work. Include a single-link event for each independent source of local failure. No independence between events is enforced. Plans list unavailable link labels. Baseline is reserved for no planned removals.

```sh
python maintenance_risk.py maintenance-example.json --verify maintenance-results.json
python maintenance_risk.py maintenance-example.json --compare --verify maintenance-comparisons.json
python maintenance_risk.py my-model.json --save new-report.json
python maintenance_risk.py my-model.json --verify new-report.json
python check_maintenance.py
```

The solver uses rational arithmetic, a minimal-cut search and a simplex method. The verifier checks connectivity by a separate traversal and searches for any uncovered failure set. Complexity can grow exponentially. This version accepts up to 18 events. The optional `python check_maintenance.py --reference` needs SciPy. It compares 1,000 random plans and 614 directed comparisons with independent linear programs over every joint state. The optional `python check_lab.py` needs Playwright and Chrome. It checks all 43,706 plan and comparison certificates across the two sliders.

For Lean replay with Mathlib and the pinned compiler use `bash check_module.sh RiskDemo RiskDemoAlternatives RiskDemoBoth RiskDemoPair`.

## Limits

The network is undirected. Sites stay operational. A connection means a path exists. The calculation does not check capacity, traffic routing, service priorities, repair times or compliance. Inputs should reflect conditions during maintenance. Real incident data, topology validation and operational review are essential before using a comparison. None of the example probabilities are measurements.
