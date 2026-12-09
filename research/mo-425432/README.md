# How much computation does a Kalman update need?

An embedded sensor-fusion engineer can precompute the gain of a fixed linear Gaussian model. The online question is then how much arithmetic is required to apply it to the latest innovation. The Lean proof establishes a quadratic worst-case cost for an **exact** scalar calculation, even with model-specific preprocessing, and a linear upper bound for a diagonal gain. The case study below quantifies what can change when a monitoring system tolerates approximation. [Original question](https://mathoverflow.net/questions/425432/is-the-kalman-filter-computationally-optimal-for-kalman-filtering) · [Proof and computational model](formal/README.md)

## Six observed sites, six estimated sites

China's Beijing monitoring network recorded hourly PM2.5 concentrations at twelve stations. This retrospective test fits a model on the first three years and evaluates a separate final year, March 2016 through February 2017. Six alternating stations in alphabetical order supply the online readings. The other six supply the evaluation targets. The scoring set contains 24,698 station-hour readings with at least 24 consecutive hours of available input. [UCI dataset and attribution](https://doi.org/10.24432/C5RK5G)

| Online update | Scalar multiplications per innovation | Difference from full filter, RMS | Error against withheld readings, RMS |
|---|---:|---:|---:|
| Dense | 72 | 0.00 | 33.47 |
| Rank two | 36 | 8.09 | 36.65 |
| Three inputs per output | 36 | 6.94 | 37.50 |
| One direct input per output and one shared factor | 30 | 4.30 | 34.76 |
| One direct input per output and two shared factors | 48 | 1.90 | 33.86 |

Both RMS columns are in µg/m³. The last calculation saves one third of the innovation multiplications for an increase of 0.40 µg/m³ in measured error. The ranking by agreement with the full filter differs from the ranking by agreement with withheld measurements. The stated Gaussian model and the physical observations are different sources of information. The operation counts exclude common prediction, subtraction, memory access and summation. Timing on a specific processor requires measurements there.

### Reproduce the comparison

The model centers each station using its training mean and fits a scalar autoregressive coefficient and a full innovation-driving process covariance on 20,464 complete adjacent-hour pairs. The observation noise is an **assumed** independent 10 µg/m³ standard deviation. It was chosen as a scenario, independently of the test results and of the instruments' stated accuracy. The filter uses a constant steady-state gain. A gap in required inputs resets the estimate to its training mean.

For gain $K$, alternative $A$ and innovation covariance $S$, the per-update excess quadratic loss from an exact prior is $\|(K-A)S^{1/2}\|_F^2$. A truncated singular-value decomposition gives the minimizing fixed-rank alternative. With at most a fixed number of nonzero entries per row, the code enumerates the sensor subsets and fits each row by weighted regression. The hybrid alternates these two fits and retains the better of two initializations. Each approximate update actually executes its sparse or factored representation.

Errors from one step can propagate to later estimates. Under this stationary model the covariance $D$ of the difference from the full filter solves $D=F_A D F_A^T+(A-K)S(A-K)^T$, with $F_A=(I-AH)F$. The implementation checks stability and verifies this result against independently solving the full error covariance of the alternative filter. The empirical scores use recursive estimates with the actual input series.

## Four monitoring sites for four fixed targets

A second test fixes Changping, Guanyuan, Nongzhanguan and Wanliu as target sites. It ranks all 70 ways to select four of the other eight stations by the training model's mean posterior variance at those four targets. All 70 layouts are evaluated on the same missing-data schedule and the same 13,931 withheld station-hours.

The model-selected layout uses **Aotizhongxin, Dingling, Dongsi and Gucheng**. Its test RMSE was 32.89 µg/m³, the lowest of the 70 in this particular year. An evenly spaced alphabetical baseline scored 39.62 µg/m³. The training model predicted respective RMS errors of 63.89 and 65.22, so the absolute model uncertainty was poorly calibrated even as it selected a useful layout. On resampling whole days in contiguous 28-day blocks, the chosen layout finished first in 1,066 of 2,000 replays. The middle 95% of relative error reductions against the fixed baseline ranged from 14.22% to 20.26%. The specific winner is less stable than its advantage over that baseline. These are historical comparisons using existing monitors and measured concentrations as proxies for the environmental state.

Download the dataset archive from UCI and use Python with NumPy and SciPy. Each command verifies the archive's SHA-256 and the alignment of the original per-station records. [UCI download](https://archive.ics.uci.edu/static/public/501/beijing+multi+site+air+quality+data.zip)

```sh
python benchmark/replay.py /path/to/beijing.zip
python benchmark/selection.py /path/to/beijing.zip
```
