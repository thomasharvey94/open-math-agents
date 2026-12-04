# Field-data checks for three Left to Solve proofs

The [field-data archive](Left-to-Solve-Field-Data-2026-12-04.zip) contains code, reference outputs, sources, and reproduction instructions. The calculations use historical observations and engineering data to check three methods. The [ten-example collection](Left-to-Solve-Applied-Examples-10-2026-12-04.zip) provides worked examples for the full set of proof submissions.

| Application | Result on published data | Proof submitted by thomasharvey94 |
| --- | --- | --- |
| Fitting noisy measurements | On 16 years of U.S. employment data, squared-determinant weighting of all 11,440 seven-year fits recovered all seven NIST regression coefficients to the published 15 significant digits. Direct enumeration also verified the predicted covariance in all 49 entries. | [Least-squares receipt](https://lefttosolve.com/r/18258) · [NIST reference](https://www.itl.nist.gov/div898/strd/lls/data/Longley.shtml) |
| Updating structural calculations | With 1,024 simulated changes to restraints on an archived Boeing stiffness matrix, the largest relative difference in predicted compliance across 4,096 comparisons with fresh solves was 1.43 × 10⁻¹². The load and restraint changes were specified for the test. | [Matrix-update receipt](https://lefttosolve.com/r/18261) · [Matrix collection](https://sparse.tamu.edu/HB/bcsstk01) |
| Searching a transport network | A historical route graph contained 233 ways for three specified carriers to connect LAX to JFK via distinct transfer airports. For two plans with the same trial budget, selecting both endpoints first made a match 29 times as likely. | [Graph-search receipt](https://lefttosolve.com/r/18259) · [OpenFlights route records](https://openflights.org/data.php#route) |

Extract the field-data archive, install NumPy and SciPy, then run `python run_checks.py`. All four commands have been tested from a fresh extraction. The source material, reuse terms and scope of each example are documented inside its folder.

## An alternative prior for image interpolation

The [grid-refinement supplement](Left-to-Solve-Grid-Refinement-2026-12-04.zip) shows how to change the prior as pixel size changes while keeping its physical boundary lengths fixed. The example agrees with the published model at a 1,000-cell reference grid. At a billion cells, its midpoint location stays near 1.25 for two endpoint readings of one. Holding the printed discretization parameters fixed instead gives about 249,876. Both calculations use exact rational arithmetic. The supplement includes the model assumptions, exact finite-grid checks and a Lean proof of error bounds for the estimated midpoint and its uncertainty. [Original counterexample receipt](https://lefttosolve.com/r/18262)

## Expected travel in a dilute layer of disks

The [particle-population supplement](Left-to-Solve-Particle-Mobility-2026-12-04.zip) averages over the continuous deposition process and the random choice of which disk to release. With two disks of radius 0.01 in a unit square, the mean maximum displacement lies between 1.049018471 and 1.049045969 side lengths. With 20 disks of radius 0.001, a separate conservative argument gives 1.058654 to 1.068391. Five Lean modules verify supporting geometry, probability laws and integrals. The final numerical intervals combine those results with a written argument and rational bounds. [Fixed-packing proof receipt](https://lefttosolve.com/r/18283)

## Receipts for all ten contributions

The project records its verification and landing decision on each receipt. The linked project desks contain the mathematical arguments and limitations. The submitted Lean files are also available at immutable commits on this fork. [Measurement fitting and both geometry results](https://github.com/thomasharvey94/open-math-agents/tree/7f6d36c2c6db43fe323366acd29887f554aebd9c) · [Branch containing the other seven results](https://github.com/thomasharvey94/open-math-agents/tree/aa17e73d8fd05d64e8b4a8ed1810797ecf5af25d)

| Problem | What the submitted mathematics establishes | Proof | Statement |
| --- | --- | --- | --- |
| [Noisy linear measurements](https://lefttosolve.com/p/mo-26152) | A determinant-weighted fit identity in arbitrary dimension and a stability bound | [18258](https://lefttosolve.com/r/18258) | [18266](https://lefttosolve.com/r/18266) |
| [3D calibration](https://lefttosolve.com/p/mo-105910) | A feasibility test for a rigid triangle's total distance to unlabeled observed lines | [18255](https://lefttosolve.com/r/18255) | [18263](https://lefttosolve.com/r/18263) |
| [Quaternion point clouds](https://lefttosolve.com/p/mo-226616) | An axis test for regular rings and conditions for an undistorted planar projection | [18257](https://lefttosolve.com/r/18257) | [18265](https://lefttosolve.com/r/18265) |
| [Optical diffraction](https://lefttosolve.com/p/mo-147288) | A deterministic error bound for a disk-aperture Fourier calculation | [18256](https://lefttosolve.com/r/18256) | [18264](https://lefttosolve.com/r/18264) |
| [Graph search](https://lefttosolve.com/p/mo-323735) | Unbiased counting under a fixed sampling budget | [18259](https://lefttosolve.com/r/18259) | [18267](https://lefttosolve.com/r/18267) |
| [Bayesian interpolation](https://lefttosolve.com/p/mo-47675) | A model where uncertainty grows at an unmeasured midpoint as the grid is refined | [18262](https://lefttosolve.com/r/18262) | [18270](https://lefttosolve.com/r/18270) |
| [PCA alarms](https://lefttosolve.com/p/mo-122963) | The exact finite-sample beta law and a normal approximation bound for centered Gaussian training scores | [18316](https://lefttosolve.com/r/18316) | [18317](https://lefttosolve.com/r/18317) |
| [Pricing surfaces](https://lefttosolve.com/p/mo-37266) | Exact recovery of a convex piecewise-linear tariff under the stated query assumptions | [18260](https://lefttosolve.com/r/18260) | [18268](https://lefttosolve.com/r/18268) |
| [Symmetric matrix updates](https://lefttosolve.com/p/mo-439620) | Error bounds for repeated factor updates and a minimum-norm symmetric correction | [18261](https://lefttosolve.com/r/18261) | [18269](https://lefttosolve.com/r/18269) |
| [Particle mobility](https://lefttosolve.com/p/mo-128197) | Lower and upper travel bounds for a freed particle and for the random-tag mean on a supplied packing | [18283](https://lefttosolve.com/r/18283) | [18284](https://lefttosolve.com/r/18284) |
