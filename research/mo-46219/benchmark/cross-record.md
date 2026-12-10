# Preserving a bearing fault marker across twelve recordings

The original worked example used one inner-race defect under no load. This replay uses all four motor loads at each of three seeded inner-race fault sizes (0.007, 0.014 and 0.021 inches) in the university's 12 kHz drive-end collection. It tests whether a repair changes the inner-race vibration marker by more than 2% on later portions of each recording. The reference is the recorded signal before artificial glitches were injected. [CWRU data table](https://engineering.case.edu/bearingdatacenter/12k-drive-end-bearing-fault-data) · [Bearing frequencies](https://engineering.case.edu/bearingdatacenter/bearing-information)

### With confirmed glitch locations

The most demanding test places 21 isolated glitches on the strongest genuine acceleration peaks within predefined windows. Each glitch has ten times the segment's root-mean-square acceleration, with alternating sign. Across the 36 held-out segments, every method in the table preserves all untagged samples exactly.

| Repair applied at 21 confirmed locations | Segments within 2% marker change | Median absolute marker change | Median tagged-sample RMSE / whole-segment signal RMS |
|---|---:|---:|---:|
| Linear time interpolation | 2 / 36 | 2.483% | 3.698 |
| Constrained wavelet repair from the original worked example | 36 / 36 | 1.403% | 2.001 |
| Local predictor fitted to drive-end data alone | 36 / 36 | 0.0387% | 0.189 |
| Local predictor fitted to drive, fan and base accelerometers | 36 / 36 | 0.0307% | 0.155 |

When the glitches are placed on a uniform grid regardless of real signal peaks, all four methods pass on every segment. The simple time interpolation therefore remains a viable choice for that easier test. The fitted predictors require earlier trusted data from the same operating condition. Their performance here supports trying them alongside the wavelet repair when such a reference segment is available.

### When the reconstruction has to find the glitches

The input for this offline replay is a recorded block whose drive-end measurements may contain a glitch. The following and preceding eight samples are available, as are the simultaneous fan and base channels. The candidate score is the absolute difference between the observed drive signal and its three-channel prediction. One threshold choice is the maximum score observed in a disjoint calibration segment. Nonmaximum suppression keeps only the strongest candidate within eight samples.

For ten-RMS glitches on genuine peaks this procedure recovered all 756 injected positions across the 36 segments. It also changed **48 original, uncorrupted sample values**. The 2% marker test passed in 36 of 36 segments after automatic repair and 21 of 36 without repair. For two-RMS glitches on peaks it recovered 676 of 756 and changed 133 additional sample values. At this smaller amplitude, all 36 unmodified contaminated segments already met the marker target. The measurements distinguish preserving this particular diagnostic feature from recovering every sample correctly.

### Reproduction

The script checks the hashes of all twelve MATLAB files. For each recording it fits the predictors on indices 8 through 32,759, after centering and scaling each predictor. The ridge penalty is fixed at $10^{-5}$ times the training count. The drive-only model uses 16 neighboring samples and omits the candidate sample; the three-channel model additionally uses 17 samples from each auxiliary accelerometer. Candidate thresholds use a separate 16,384-sample calibration segment beginning at 32,768. The three disjoint 16,384-sample test segments start at 65,536, 81,920 and 98,304. No target sample from those test segments enters the fit. Peak selection uses the uncorrupted segment only to construct the adversarial test position. After injection, the automatic procedure receives the corrupted drive record and its two auxiliary channels.

The fault marker is the magnitude of the envelope spectrum in a ±3 Hz window around $5.4152\,\mathrm{RPM}/60$, after filtering acceleration to 2–4 kHz. Each recording supplies its own RPM. The [independent check](check_cross_record.py) reproduces all 72 reported drive-linear and three-channel overlap biases using a two-sided bandpass/Hilbert construction and augmented least squares. All comparisons concern a single test rig, the specified seeded inner-race faults, isolated injected impulses and correlation within the same recording. Sustained sensor dropouts, changed operating regimes and prospective plant alarms need separate tests.

Run `python -I cross_record.py /path/to/cache --download --csv-prefix cross-record` with NumPy, SciPy and threadpoolctl installed, followed by `python -I check_cross_record.py /path/to/cache`. Source files are fetched only from the university's links. [Source manifest](cross-record-sources.json) · [Replay](cross_record.py) · [Tagged repairs](cross-record-repairs.csv) · [Tagging counts](cross-record-tags.csv) · [End-to-end results](cross-record-blind.csv)
