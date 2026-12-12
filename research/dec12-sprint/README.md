# Signal and storage

Download [lab.html](lab.html) and open it locally in a modern browser. It contains the data for all three interactive examples and does not contact a server. Select the question you want to investigate. Each study has its own README and test commands.

## Battery reserve

The first two plans keep the same daily target while changing starting energy. The third sets a different target. With the same daily limits, starting full and using spare room to recharge reduced missed days from 29 to 11 out of 256 compared with the half-full, minimum-recharge baseline. Conversion losses increased from 84.06 to 98.52 kWh. Both effects are simulated.

The separate 100 kW example is retrospective. Four consecutive readings force 2,719/450 kWh of usable energy. Another day forces 13.312 kW of discharge power. Lean checks these lower bounds. Rational replay shows that both suffice together on these traces with 20 kW charging and 90% efficiency each way. The controller assumes the current interval average is available before acting. Historical import records cannot validate real-time operation.

See the [warehouse reserve study](../arxiv-2611.18946/dec12-energy-sprint/README.md) and [meter provenance](../arxiv-2611.18946/dec12-meter/README.md). Data derived from [Open Power System Data, Household Data, 2020-04-15](https://data.open-power-system-data.org/household_data/2020-04-15/) under CC BY, CoSSMic industrial warehouse imports. The extract differences cumulative readings using the later bin as the nominal label.

## MRI and CT test patterns

* In the [MRI experiment](../dec12-mri/README.md), try Fourier line 2, then line 1. The former contains no additional information for this pair. In a separate 31-case swap test the best two-line choice improves the worst-case signal gap by about 2.375 times relative to the first two odd lines. This is specific to the simulated set.
* In the [discrete CT experiment](../dec12-projection/README.md), start with two faulty bins. Compare the two diagonals with the 17-bin pair. Allow one entire view to be lost and try the 27-bin trio. These results cover the 90 patterns and six candidate views in the benchmark.

Both are synthetic reconstruction tests. They do not establish clinical performance or scanner settings. For background see [MR artifacts and k-space](https://pmc.ncbi.nlm.nih.gov/articles/PMC4613875/) and [limited-view CT](https://pmc.ncbi.nlm.nih.gov/articles/PMC2905459/).

## Common mathematical test

A measurement separates two specified alternatives if their predicted readings are more than twice the allowed error apart. At equality their midpoint fits both. If up to q measurements may instead be arbitrarily corrupted at unknown positions, the exact condition for distinguishing the alternatives is **more than 2q separating measurements**. The two explanations can discard different positions. When missing positions are known, losing up to q requires only more than q separating measurements before the loss.

[SensorMargin.lean](SensorMargin.lean) proves the midpoint and erasure results. [Fault.lean](Fault.lean) proves the arbitrary-error criterion in any real normed vector space, including complex signals viewed as real vectors. The criterion uses independent error bounds for each retained measurement. These theorems do not certify the implementations or physical acquisition.

Run `bash check_module.sh Fault` with Lean 4.33.1 on PATH and MATHLIB_PROJECT pointing to a built Mathlib checkout at 0df444a360eaa60ab8c11dca51a86af692955474. Run `python build.py --verify` to compare the HTML with the exact input tables. The optional `python test_lab.py` needs Python Playwright and Chrome.
