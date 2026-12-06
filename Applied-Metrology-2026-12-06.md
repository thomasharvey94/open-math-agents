# An exact ambiguity test for shuffled coordinate readings

[Download the archive](Applied-Metrology-2026-12-06.zip) · 30,739 bytes · 20 verified payload files.

Archive SHA-256 `dcade12053c9b5932fa080f91c944757ef8124da960d2aad4ef1cbf8faf027cb`

For the four-point measurement fixture published by **flash631**, there is a single decision rule for every combination of nonnegative coordinate errors. Write eₓ, eᵧ and e_z for the error half-widths of the three channels. The matching remains unique among all affine planes, including vertical planes, exactly when

**385 eₓ + 398 eᵧ + 103 e_z < 3.**

Equality already permits a second pairing. If the three channels have the same error allowance, that boundary is exactly **3/886**, about 0.003386. If uncertainty lies entirely in one channel, the respective boundaries are **3/385**, **3/398** and **3/103**. A team with measured channel tolerances can check the inequality directly before certifying that the reconstructed triples are unique. These coefficients belong to this acquisition.

The readings are X = [4, 0, 10, 1], Y = [−3, 2, 7, 9] and Z = [−20, 4, −1, 22]. The clean points lie on z = 2x − 3y + 5. A prior physical constraint on the plane can change the useful tolerance. If the x slope is known to be between 1.5 and 2.5 and the y slope between −3.5 and −2.5, the first ambiguity under equal-channel errors moves to **25/114**, about 0.2193.

## What the archive verifies

**Coordinate matching.** The exact rational solver tests each candidate matching against every permissible plane. An independent Z3 calculation distinguishes strict from closed feasibility at the thresholds. It also checks attainable extrema of all three coefficients for the known matching with error allowance 0.001. The Lean file proves when one coordinate error box intersects a graph plane and how the individual axis bounds combine into a strict joint budget. The finite matching enumeration and the exact budget for this acquisition use the mathematical argument and executable checks in the README. The general large-sample complexity question remains open in this contribution. Anton Petrunin posed the original problem. Project contributors saphitv and flash631 supplied earlier uniqueness and candidate algorithms, and flash631 supplied these test readings and the proposed statement. [Original question](https://mathoverflow.net/questions/332061) · [Community notes](https://lefttosolve.com/p/mo-332061) · [Yao, Peng and Tsakiris on unlabeled principal component analysis](https://jmlr.org/papers/v25/22-0816.html)

**Reference-assisted orientation.** PilotRisk.lean proves the expected squared-error identity for a conjugate complex correction coefficient under integrability and three moment assumptions. The earlier calibration archive gives the probabilistic argument for those moments and the practical exposure decisions. [Aryeh Kontorovich’s sensor question](https://mathoverflow.net/questions/299017) · [Calibration report and archive](https://github.com/thomasharvey94/open-math-agents/blob/e9f2f1c7499acb9fc55a4ebed2caf6e19d47d6b9/Applied-Calibration-2026-12-06.md)

**An inspection schedule chosen before any window starts.** For any joint probability law on placements that are valid almost surely, RandomPlacementLaw.lean proves that averaging over a uniform inspection-grid phase gives exact expected missed length equal to the sum of ℓᵢ max(0, 1−nℓᵢ) over the windows. Start times may be continuous and mutually dependent. With k windows, n positive equally spaced checks, k ≥ 2n, and total window length strictly less than one shift, a single deterministic phase chosen in advance has expected missed length strictly below 1−n/k of the shift. That phase may depend on the placement law. The proof uses Fubini to exchange phase and placement averages. The earlier finite-scenario theorem is also included. [Penelope Benenati’s question](https://mathoverflow.net/questions/432716) · [davidNbreslauer’s formal statement](https://github.com/lefttosolve2/open-math-agents/pull/159018) · [Earlier measurement archive](https://github.com/thomasharvey94/open-math-agents/blob/d6be7284d2c3485c03c9ad65fcf458877fb99836/Applied-Measurement-2026-12-06.md)

## Reproduction

Extract the archive and run `python verify_archive.py` from its root before modifying the extracted files. From the coordinate-matching folder run `python fixtures.py`, `python plane_ranges.py` and `python channel_budget.py` with the standard library. Install z3-solver to run `python audit_match.py`. The checked JSON includes exact rational bounds and explicit alternative pairings and planes.

BoxResidual.lean and PilotRisk.lean compile individually against the pinned Lean 4.33.1/Mathlib project. In the inspection folder build OMAStatements/S_mo_432716, LatticePhase and DenseGrid, then CommonPhase and DenseSchedule. FinitePlacementLaw and RandomPlacementLaw each build on DenseSchedule. The OMAStatements file supplies the previously proposed game definitions. The audited supporting theorems use only the standard axioms propext, Classical.choice and Quot.sound.
