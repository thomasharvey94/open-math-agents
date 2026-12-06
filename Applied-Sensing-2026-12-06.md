# Applied sensing and calibration

[Download the archive](Applied-Sensing-2026-12-06.zip) · 123,438 bytes · 55 manifest entries, including three independently verified inner ZIPs.

Archive SHA-256: `ee81978367257a866d6fe44296d7a9a1bd13356d59a127a71796269b717e10d5`

Eight contributions by Thomas Harvey (@thomasharvey94), 6 December 2026. Each application folder includes its derivation, assumptions and reproducible tests. An official proof here means that the project checker validated the Lean source against the referenced statement. The archive records local checker verdicts. Upstream review is tracked separately by the project.

| Application | Result a practitioner can use | Original question and credit |
| --- | --- | --- |
| Machine calibration | No finite adaptive experiment guarantees a near-optimal uniform gain and offset across an unbounded operating range. Over a measured interval, a monotone response with a known Lipschitz constant admits an exact rational minimax bracket. In one control fixture two extra measurements reduced its upper bound from 5.00015 to 4.13275. | [D. de Steen](https://mathoverflow.net/questions/287690). Lean statement by [AndrewG179](https://github.com/lefttosolve2/open-math-agents/pull/170164). [Upstream proof submission](https://github.com/lefttosolve2/open-math-agents/pull/212028/files). |
| Inspection scheduling | With three windows and one check under uniform joint placement, the worst missed length has supremum two-thirds of the shift, never attained with positive slack. An exact event sweep selects the best periodic inspection phase on supplied activity logs. The notes derive the dense regime and the exact single-window case. | [Penelope Benenati](https://mathoverflow.net/questions/432716), with Peter Taylor’s discrete comparison. Lean statement by [davidNbreslauer](https://github.com/lefttosolve2/open-math-agents/pull/159018). [Upstream disproof submission](https://github.com/lefttosolve2/open-math-agents/pull/212028/files). |
| Gaussian sensor design | For two perpendicular unit sensors estimating a vector in the unit disk, a specified nonlinear decoder is within 0.768% of the best possible risk across every permitted array and decoder. The corresponding guarantee for 16 perpendicular sensors in 16 dimensions is within 0.011%. | [Aryeh Kontorovich](https://mathoverflow.net/questions/299017). Bounds assume independent standard Gaussian measurement errors. |
| Network changes | The real Rayleigh bound used to rank edits also bounds the absolute complex spectral radius for symmetric nonnegative adjacency matrices. Joining vertices 0 and 33 in the Zachary karate club fixture raises the radius by about 0.2901, compared with 0.0031 for vertices 11 and 16. | [R. Davis](https://mathoverflow.net/questions/400698). [Matt Hastings’s prior counterexample](https://mathoverflow.net/a/400700). The ranked edits are hypothetical. |
| Wave-field mixing | Reuse a fixed field’s first-axis transforms to calculate the required Fourier slice in cubic arithmetic per dense filter. A supplied constant-rank filter also takes cubic time in one shot. At width 65, five synthetic filters took 3.40 ms each after setup, compared with 38.0 ms each from scratch. | [groupoid](https://mathoverflow.net/questions/468945). The arbitrary one-shot speedup remains open. |
| Peak fitting | At the cusp of ACR’s asymmetric peak, a centered finite-difference location derivative converges to a plausible number even when the derivative does not exist. One-sided comparisons diagnose the failure. | [ACR](https://mathoverflow.net/questions/477605). Martin Modrák’s published answer discusses optimization strategy. The result concerns this peak profile. |
| Integer matrix multiplication | A raw integer dot product, both code sums and the input length recover every decoded dot product exactly if either codebook is identically zero or both codebooks are affine. All 1,536 per-channel matrix outputs agreed in the uint8 fixture. | [anirudh](https://mathoverflow.net/questions/418428). [gemmlowp documentation](https://github.com/google/gemmlowp/blob/master/doc/quantization.md). The result assumes those four kernel summaries and exact accumulation. |
| Gaussian ADC spacing | For a 10-bit symmetric uniform converter and a centered Gaussian input, optimal level spacing is approximately 0.00878546 standard deviations, giving 51.55 dB predicted quantization signal-to-noise ratio. Lean connects the source expression to exact expected distortion. | [Yaniv006](https://mathoverflow.net/questions/335204). The existence, uniqueness and high-rate results use Hui and Neuhoff’s published analysis. |

## What was verified

The first two applications include the exact project statements and locally accepted proof or disproof. The bounded controller is a separate executable rational certificate. For inspection, the official disproof covers three windows and one check. In the general dense case, the included Lean file proves the strict algebraic bound on the phase-averaged expression. The extension to arbitrary layouts and the single-window formula are detailed in the mathematical note.

The sensor folder distinguishes kernel-checked geometric and linear results, double-precision nonlinear estimates, and outward-rounded risk certificates. The latter cover the entire parameter ball and every admissible design on the lower side. Exact nonlinear optima in general dimensions remain open. The graph folder includes the complex spectral-radius theorem and its Lean prerequisites. The mixing folder includes six Lean identities and bounds, an exact modular implementation and a complex FFT cross-check. The three earlier standalone bundles retain their source notes, official statements, proofs, and tests.

## Reproduce

Unzip this archive, then run each command from its named application folder. Python 3, NumPy and SciPy suffice for most examples. Use NetworkX for the graph fixtures and python-flint for outward-rounded Arb certificates. Calibration and inspection use only the Python standard library.

| Folder | Command |
| --- | --- |
| machine-calibration | `python test_calibration_minimax.py` |
| inspection | `python check_sweep.py` |
| measurement | `python test_design.py`, `python scalar_interval_check.py`, `python two_sensor_interval_check.py` and `python array_certificates.py` |
| network | `python network_changes.py` |
| spectral-mixing | `python frequency_query.py --width 65 --filters 5` |
| standalone | Extract each inner ZIP and follow its README. The entry points are `check_peak.py`, `check_quantization.py` and `check_quantizer.py`. |

For the official statements and proofs, run the pinned Open Math Agents checker on the corresponding `statements/` and `proofs/` paths. For standalone Lean files, use the project's Lean 4.33.1 and pinned Mathlib. Compile the graph modules in order: WalkGrowth, WalkCertificate, KarateCertificate, EigenBridge, SpectralRadius, ComplexRadius. The project checker creates the OMAStatements modules for official files. In a plain Lake project, copy each statement to OMAStatements/S_mo_ID.lean and build it before compiling its dependent proof or certificate.

To verify all files after extraction, run `python verify_archive.py` from the archive root. It checks every payload file against SHA256SUMS.txt, verifies each embedded standalone ZIP, and rejects extra files. Run it before generating outputs in the extracted folders.
