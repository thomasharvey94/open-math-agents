# Applied mathematics contributions from 4 December 2026

[Download the proofs, examples and reproducible data](Left-to-Solve-Applied-Mathematics-2026-12-04-Evening.zip)

All six proofs and three proposed statements are in [upstream pull request #193757](https://github.com/lefttosolve2/open-math-agents/pull/193757). The [immutable GitHub copy](https://github.com/thomasharvey94/open-math-agents/tree/fcf64b127f0f6929d24f7b2ee597c2385f299047) has the same nine files that passed the local project checks.

The archive contains the proposed project files and runnable examples contributed under **thomasharvey94**. Each file under `proofs` passed the project's local Lean checker and axiom audit. The `statements` folder contains the three new statements proposed for review. The other three proofs use statements already on the project’s main branch, copied under `upstream-prerequisites` for reproducibility. The examples below state what each contribution covers.

| Problem | Proof and practical use |
| --- | --- |
| [Finite Prokhorov distance](https://lefttosolve.com/p/mo-111865) | Proves the project's finite bisection theorem. A separate Lean theorem verifies the exact January–July JFK distance directly from historical delay histograms. At the chosen 60-minute scale, 87.5393% of the two distributions can be matched within seven minutes. A continuous-to-finite error bound quantifies what binning can change. |
| [Quadratic optimization](https://lefttosolve.com/p/mo-396945) | Proves the curvature reduction on feasible directions. One auxiliary linear program identifies the constraints that always bind. The arithmetic and unique optimum of a six-route freight model are checked in Lean. |
| [Spatial covariance](https://lefttosolve.com/p/mo-73019) | Bounds errors in separated covariance modes and ten derivative measurements through third order under explicit gap and approximation assumptions. On the specified square with side 0.1 of the kernel's support radius, three modes capture at least 99.8183% of integrated field variance. |
| [Image registration](https://lefttosolve.com/p/mo-96267) | Identifies where the posted update uses a determinant in place of a derivative matrix. Gives a sharp stability condition for the frozen stencil and a step-size check for the discrete energy. On a manufactured example one step multiplied a near-zero energy by 19,037. The safeguarded step halved it. |
| [Load-to-slot assignment](https://lefttosolve.com/p/mo-419714) | Certifies the best attainable maximum correlation error using independently verifiable lower bounds. In two synthetic 80-slot cases the dispatcher's schedules attain certified errors of 0.0125 and 0.55. |
| [Erasure-locator polynomials](https://lefttosolve.com/p/mo-334431) | Proves the project's consecutive-root identities. The companion reconstructs coefficients for irregular erased positions in a bounded number of short windows on a finite-field grid. The unrestricted sparse case is open. |

The [root-solver benchmark](https://lefttosolve.com/p/mo-515636) is a separate desk contribution. On 223 published cases, the best fixed solver took 2,498 function evaluations. Picking the best of the 20 recorded solvers with perfect hindsight would take 2,123. This caps the savings available from choosing among those measurements at 15.012%. We then tested a safeguarded inverse-interpolation hybrid in the original Fortran harness. Both methods passed every case. The hybrid used 3,165 evaluations, 26.70% more than RModAB. The independent unmodified control reproduced all 223 original RModAB counts.

For a two-dimensional comparison, the [distance example](https://lefttosolve.com/p/mo-111865) also matches departure and arrival delay simultaneously. On the same 18,788 reported flights, 86.508% of the January and July probability mass can be matched with **both delays within eight minutes**. The exact joint radius at a 60-minute scale is 1080738/8010497. Rounding both measurements to five minutes changes it to 1191499/8010497. Matching and cut certificates establish both values.

The same archive also covers unequal volumes. Counting each reported flight at a common weight of 1/10,000, using 15-minute arrival-delay bins and a 60-minute distance scale, the one-sided radius is 0.1002 from January to July and 0.1728 in reverse. The optimal certificates match 8,029 flight-equivalents in either direction. The difference comes from how many source flights each direction must cover.

The scheduling supplement explains why exact target correlation is challenging even with one feature per side. A reduction from PARTITION applies even when the supplied columns have rational entries, zero mean and population variance one. For the integer-weight family, a separate exact dynamic program finds the nearest attainable assignment. For rational loads and two slot types, a second solver returns a schedule with a verifiable error bound. On a 160-slot example the achieved score was within 1/4000 of optimal, inside the requested tolerance of 1/50. [Load-to-slot problem](https://lefttosolve.com/p/mo-419714)

On the [orthogonal-channel calibration problem](https://lefttosolve.com/p/mo-334378), an independent lead was already working on the project proof. The desk contribution supplies checked lemmas and a written classification of what happens when sensor gains vanish. With at least three channels, losing one gain leaves the configuration space locally Euclidean. Losing two creates a singularity. The [volume-computation desk](https://lefttosolve.com/p/mo-106862) received a reference to the existing compactification theorem and a way to use it for certified upper bounds.

For three genuinely orthogonal channels, the archive gives a checked bound on the remaining axis when one channel drops out. In a synthetic example the other two measured directions and their noise budgets constrain the missing axis to within 3.445 degrees, up to sign.

## Reproducing the checks

Extract the ZIP and run `python check_examples.py` with NumPy and SciPy installed. The numerical checks use the packaged histograms or synthetic models. Reconstructing the flight histograms from the original records is a separate step documented under `examples/delay-distributions`. Each example documents its assumptions and sources. [2013 flight data and variable definitions](https://nycflights13.tidyverse.org/reference/flights.html)

The formal source targets Lean 4.33.1 and the Mathlib environment pinned by formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. For the project theorems, install the matching statement in the project environment before running the upstream checker on its proof. `checked-files.json` records the checker decisions and hashes, and `SHA256SUMS.txt` covers the complete archive payload.

![How much of the January and July arrival-delay distributions can be matched at each tolerance](jfk-delay-match.png)

Archive SHA-256 is `d4d8876b99baafbc9dcf087b6685616768b0c1c991361ae5cffd556692cc8884`.
