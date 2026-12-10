# How much delay can a position estimator tolerate?

At time 24 seconds in the one-dimensional tracker below, observations up to two seconds old meet a two-sigma position budget of ±2 metres. A three-second delay exceeds the budget. These are model predictions for a specified tracker and noise level. [Original filtering question](https://mathoverflow.net/questions/180443)

| Age of newest position reading | Predicted position at 24 s | Two-sigma half-width |
|---:|---:|---:|
| 0 s | 20.157 m | 1.200 m |
| 1 s | 20.357 m | 1.500 m |
| 2 s | 20.218 m | 1.860 m |
| 3 s | 20.257 m | 2.270 m |
| 4 s | 20.009 m | 2.721 m |

## Prediction from the last received reading

Suppose the measurements received form a complete prefix through time $s=t-N$. Run the ordinary filter through $s$ to obtain its posterior mean $m_s$ and covariance $P_s$. With known controls, $N$ prediction steps give the current conditional mean and covariance. Write $b_k=B u_k$ and $Q_k$ for the covariance of the centered disturbance added between $k$ and $k+1$. The disturbance must be independent of the state and observations available before the step.

$$
m_{t\mid s}=A^N m_s+\sum_{j=0}^{N-1} A^{N-1-j} b_{s+j},
\qquad
P_{t\mid s}=A^N P_s (A^N)^T+\sum_{j=0}^{N-1} A^{N-1-j} Q_{s+j} (A^{N-1-j})^T .
$$

For streaming data with a fixed delay, keep the ordinary filter at the timestamp of the newest reading. When the next reading arrives, update that filter at its own timestamp and propagate to the current time. Equivalently, if $K_{s+1}$ is its ordinary gain, the correction to the current one-step prediction is $A^N K_{s+1}(y_{s+1}-C m_{s+1\mid s})$. The noise accumulated during the delay remains part of the uncertainty. Gaps in the received prefix call for a filter at the actual observation timestamps.

## Position tracker used for the calculation

The [project statement](statements/mo-180443.lean) and [complete proof](proofs/mo-180443.lean) handle any finite-dimensional linear state and observation history, every fixed delay, and the covariance of arbitrary pairs of directions. They use centered, square-integrable innovations independent of the prior history. The [local checker verdict](proof-verdict.json) reports the three standard Lean axioms. Gaussianity enters the coverage calculation below.

One-second steps advance position by the current velocity and half of the acceleration. They advance velocity by the full acceleration. The prior at time zero has mean position 10 m and velocity 0.5 m/s, with independent standard deviations of 2 m and 0.5 m/s. The errors in the known acceleration are independent Gaussian draws of standard deviation 0.1 m/s² held over each step. The position measurement errors are independent Gaussian draws of standard deviation 1 m. The synthetic commands and readings are defined in the [replay](telemetry.py).

If the filtered position variance, position–velocity covariance and velocity variance are $p,c,v$ at the last observation and the step acceleration variance is $q$, the delayed position variance is

$$p+2Nc+N^2v+qN(4N^2-1)/12.$$

The last term is the sum of squared impulse responses of independent acceleration errors. A two-sigma interval has 95.45% marginal coverage under the specified Gaussian model. The reported threshold uses the exact test that the position variance is at most one square metre. Coverage is evaluated at the target time.

Run `python telemetry.py` to reproduce the table. At each of the 25 possible delays it compares both state means and all three covariance entries against direct conditioning in the joint Gaussian model. The direct method orthogonalizes the received observations in the independent noise coordinates. Both calculations use exact fractions until display. The [Lean formulas](Propagation.lean) prove the general matrix unrolling identity and the cubic delay term. Run `bash check-propagation.sh` with the project's pinned Lean environment.
