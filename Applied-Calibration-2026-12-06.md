# Calibrating the absolute orientation of a sensor array

[Download the calibration archive](Applied-Calibration-2026-12-06.zip) · 34,538 bytes · 22 verified payload files.

Archive SHA-256 `dc1f9fd4c2cbc21b915458390f3c02e72751b9b6a2ec060860d9bbb52720f10b`

A planar instrument must estimate a signal in the unit disk with worst-case mean squared error at most **0.660**. Suppose each sensor has unit gain and independent standard Gaussian noise. If the relative sensor angles are calibrated but the entire mount can turn by an unknown amount, two perpendicular sensors meet the target for every common rotation up to **7.01549°**. Above **7.01570°** every possible two-sensor design and decoder fails the target. The best achievable two-sensor tolerance lies in that narrow interval. These are common rotations of the whole mount. The earlier measurement archive treats errors in the angle between the sensors. [Previous measurement archive](https://github.com/thomasharvey94/open-math-agents/blob/d6be7284d2c3485c03c9ad65fcf458877fb99836/Applied-Measurement-2026-12-06.md)

Alternatively, the instrument can observe a known unit reference before measuring the target. Assume one target exposure, a common fixed but entirely unknown orientation, and independent reference exposures on the same array. The minimum number of reference exposures depends strongly on the sensor count:

| Unit-gain sensors in the balanced planar array | Minimum reference exposures | Worst-case error with one fewer | Worst-case error at that count |
| ---: | ---: | ---: | ---: |
| 2 | **68** | 0.66004265 | 0.65996571 |
| 3 | **3** | 0.70722455 | 0.65985656 |
| 4 | **2** | 0.71602197 | 0.61348504 |

For the two-sensor design even perfect orientation calibration leaves an error of about 0.65485120, close to the 0.660 specification. All nine exposure decisions in the archive include certified bounds at both adjacent counts. The three same-array decisions use per-exposure signal-to-noise ratios of 1, 1.5 and 2. The other six use separate reference channels with ratios of 1 or 4.

## What is known and what was checked

**Perfectly known orientation.** For a fixed balanced array with n signal components and m unit sensors, the projected observation has isotropic noise variance n/m per component. Marchand and Perron’s Theorem 7 identifies the minimax decoder when the noise-standardized ball radius is at most the square root of n. This covers n ≤ m ≤ n² for the stated arrays. The archive supplies numerical enclosures for twelve fixed arrays. The two-perpendicular-sensor risk lies between 0.6548511969369811 and 0.6548511969369812. Its comparison with the earlier all-design lower bound leaves open whether any other two-sensor geometry improves it. [Marchand and Perron](https://doi.org/10.1016/S0167-7152(02)00089-5) · [Original measurement-design question by Aryeh Kontorovich](https://mathoverflow.net/questions/299017)

**Bounded or measured orientation.** For a fixed balanced planar array, the application notes derive both the worst-case risk given an angular tolerance and the risk with an independent reference exposure. Arb interval arithmetic evaluates the resulting risk and threshold formulas. The independent finite-sample audit tested 6,291,456 target/reference pairs at two target variances, four pilot signal-to-noise ratios and three signal radii. The largest discrepancy from separate numerical quadrature was 2.42 Monte Carlo standard errors. The Lean support files check the specific algebraic identities described in each note. The probability-model and minimax arguments appear in the mathematical notes.

**Periodic inspections.** Six checked common-phase results establish that a contained interval with endpoints a and b has miss probability max(0, 1−n(b−a)) under n equally spaced checks. Two further Lean theorems add the weighted misses and give a useful scheduling guarantee. For each fixed valid placement of k windows with k ≥ 2n, some common phase misses strictly less than 1−n/k of the shift. This phase may depend on the placement. The existence of a phase chosen in advance under an arbitrary random placement law remains outside the checked result. [Penelope Benenati’s original question and Peter Taylor’s discrete comparison](https://mathoverflow.net/questions/432716) · [davidNbreslauer’s formal statement](https://github.com/lefttosolve2/open-math-agents/pull/159018)

## Reproduction

Extract the ZIP and run `python verify_archive.py` before generating any new outputs in its directories. In the sensor folder, run `python tight_frame.py`, `python orientation_budget.py`, and `python pilot_budget.py` with python-flint for the checked numbers. Run `python audit_tight_frame.py`, `python audit_orientation.py` and `python audit_pilot.py` with SciPy and NumPy for independent checks. In the pinned Lean 4.33.1/Mathlib project, compile LatticePhase before CommonPhase. The sensor notes, accompanying tests and inspection scope note give details needed for review.

Calculations, formal support and reproducible tests by Thomas Harvey (@thomasharvey94), 6 December 2026. This supplement credits Marchand and Perron’s known fixed-array result and applies it to the calibration decisions above.
