# How accurate is a forced oscillator's predicted displacement?

The source asks how to recover displacement from initial conditions in a damped, periodically forced Duffing equation, including trajectories that pass through zero amplitude. The Lean development gives a nonsingular rotating-coordinate formulation and a finite-time bound for the difference between a simulated trajectory and an exact one. The benchmark tests a second question a vibration engineer faces in practice. How much of the discrepancy with a measurement comes from the numerical trajectory, the forcing reconstruction or the physical model? [Original question](https://mathoverflow.net/questions/382717) · [Mathematical derivation](formal/README.md)

## Measured oscillator response

Silverbox is an electronic analog of a damped mechanical oscillator with cubic restoring force. We use the authors' three evaluation windows from the original SNLS80mV record at 610.35 Hz. An initial position and a first-difference velocity use the first two recorded outputs. After initialization the simulations run freely with the measured drive; the first 50 samples are excluded under the benchmark rules. The fit uses seven complete 8,192-sample multisine periods wholly inside the training window. [Silverbox benchmark and data](https://www.nonlinearbenchmark.org/benchmarks/silverbox) · [Authors' data loader](https://github.com/MaartenSchoukens/nonlinear_benchmarks)

| Held-out measurement | Scored samples | Linear oscillator, filtered input RMSE | Duffing, linear input interpolation RMSE | Duffing, filtered input RMSE |
|---|---:|---:|---:|---:|
| Multisine | 21,638 | 6.984 mV | 2.625 mV | 0.339 mV |
| Full increasing-amplitude input | 40,425 | 14.471 mV | 2.830 mV | 0.459 mV |
| Increasing-amplitude input within training range | 31,950 | 6.631 mV | 2.075 mV | 0.348 mV |

On the held-out multisine, the cubic restoring term and the intersample drive model both materially change the prediction. Halving the integration step with the same piecewise-linear drive changes the predicted output by at most 0.034 mV. Reconstructing the sampled drive using a Kaiser-windowed sinc filter changes measured RMSE by 2.286 mV. This is an offline replay of a prerecorded input. The physical input between samples was not observed. These measurement errors concern the real electronic system and include model mismatch, calibration, sampling and experimental noise. [Wigren and Schoukens, measured system identification datasets](https://doi.org/10.23919/ECC.2013.6669201)

The fitted equation uses sample periods as time units, centered measured volts divided by 0.05 for input and output, and four coefficients. For the nonlinear model they are damping 0.068720964034, linear stiffness 0.494557755809, input gain 0.499375902650 and cubic stiffness 0.004933155659. Training uses the frequency-domain equation on nonzero frequencies below 130 Hz. Both the linear and cubic fits solve least squares, using the same data and frequency range. The physical benchmark uses broadband excitation. The original sinusoidal forcing is a special case of the trajectory bound.

## An independently checkable trajectory enclosure

For an exact displacement $x$ and approximant $y$, let $e=x-y$ and let $a=k+b(x^2+xy+y^2)$ be the restoring-force slope between them. If the damping coefficient is $2\gamma$, use error coordinates $(c e,e'+\gamma e)$. Their linear part has diagonal entries $-\gamma$ and off-diagonal entries $c$ and $-(a-\gamma^2)/c$. The largest eigenvalue of its symmetric part is $-\gamma+|c^2-a+\gamma^2|/(2c)$. A bound on the forcing residual then propagates the error norm over each time interval. This rate can be negative, which lets damped portions of the record reduce earlier error.

The generator stores rounded rational endpoint position, velocity and drive. The independent Python checker constructs a quintic Hermite polynomial on each panel, matching the equation's acceleration at both endpoints. It converts the polynomial and its residual to Bernstein coefficients and encloses their ranges by the convex hull property. A hypothesized error tube bounds $a$. The checked error stays strictly inside that tube on every accepted panel. The checker computes its bounds with fractions, including an upper bound for the exponential. It needs no ODE solver or numerical library. The certified motion starts at the witness's specified initial state and uses the specified piecewise-linear drive and rounded coefficients.

Across the **entire held-out multisine**, 21,687 sample periods and 86,748 panels, the certified maximum absolute discrepancy between the quintic path and the mathematical model was **0.016537 mV** (rounded up). The endpoint discrepancy was at most 0.000733 mV. Of the panels, 80,412 had a negative upper bound on the local growth rate. These enclosures concern the piecewise-linear input model. Comparing an enclosure with the measured discrepancy helps identify where refining the simulator has little leverage.

## Reproduce

Download the Silverbox archive from the authors. The data loader checks SHA-256 before reading the original MATLAB record. Python, NumPy and SciPy reproduce the model fits, replay and witness generation. The three short witnesses ship with an independent standard-library checker. The longer witnesses can be regenerated from the public input. [Silverbox download](https://drive.google.com/file/d/17iS-6oBUUgrmiAcrZoG9S5sOaljZnDSy/view?usp=sharing)

```sh
python benchmark/silverbox.py /path/to/SilverboxFiles.zip
python -S benchmark/check_path.py
python benchmark/make_paths.py /path/to/SilverboxFiles.zip full.json --full
python -S benchmark/check_path.py full.json
```

These results give finite-horizon displacement and peak-error bounds. Establishing resonance overlap or chaos requires independent information about the periodically forced dynamics.
