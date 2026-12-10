# How large could survey error be when response dependence is unknown?

In the source's 100-person example, the worst possible squared error of the optimally predicted population mean has **supremum 0.5**, over both the joint response law and the positive-definite Gaussian correlation matrix. Assuming independent responses at the same individual rates gives a supremum below **0.0211965**. The gap matters when failures can affect many respondents together. Each outcome has variance one and the response indicators are independent of outcome values. The optimal predictor here knows the covariance.

## Bound using only the individual response probabilities

Order the 100 people by increasing response probability, so person $i$ has $p_i=(99+4i)/990$, with $0\le i\le99$. Let $S$ be the sum of their outcomes, $v=\operatorname{Var}(S)$ and $c_i=\operatorname{Cov}(S,Y_i)$. Thus $\sum_i c_i=v$. For any observed set $O$, using no observation gives squared prediction risk $v$. Using person $i$ alone gives risk $v-c_i^2$, since the unit-variance measurement has optimal coefficient $c_i$. The optimal predictor from the full observed set saves at least $\max_{i\in O}c_i^2$, with an empty maximum of zero.

A set of $k>0$ people is hit by the response set with probability at least its largest individual response probability, hence at least $p_{k-1}\ge k/200$. Apply this to the sets of people with $c_i^2\ge t$ and integrate over $t>0$. The expected maximum is at least $\sum_i c_i^2/200$. Cauchy–Schwarz makes this at least $v^2/20000$. The expected risk for the sum is therefore at most

$$v-v^2/20000=5000-(10000-v)^2/20000.$$

For a positive-definite unit-diagonal covariance every off-diagonal correlation is strictly less than one. Thus $v<10000$ and the risk is strictly below 5000 for each admissible model.

## Why the bound is sharp

The [Lean proof](RobustConnection.lean) verifies the least upper bound for the project's exact Schur-complement risk. It uses the [marginal coverage theorem](MaskRobust.lean). The [connection to the source model](connection.md) identifies the choices of covariance and response law over which the supremum is taken.

Draw one integer uniformly from 0 through 989. Observe person $i$ when this draw is below $99+4i$. The construction preserves every required marginal and leaves all 100 people missing on exactly 495 draws. Independently draw Gaussian outcomes with covariance $(1-\varepsilon)\mathbf1\mathbf1^T+\varepsilon I$, where $0<\varepsilon\le1$. This covariance is positive definite with unit diagonal. When everyone is missing, the conditional risk is the unconditional variance $10000-9900\varepsilon$. Other masks have nonnegative risk. The expected sum-risk is at least $5000-4950\varepsilon$, which can approach 5000 arbitrarily closely. Divide by $100^2$ for the mean. If singular covariances are admitted using conditional expectation, identical outcomes attain the endpoint in this response design.

The [exact replay](replay-robust.py) also holds one positive-definite covariance fixed while changing only the joint response pattern. With identical individual probabilities and $v=5027$, two designs have sum-risks near 2696.3320 and 64.8199. These are illustrations at a fixed covariance. The supremum above ranges over covariances too. The [independent-response calculation](README.md) and [Kay0k1's earlier semidefinite formulation](https://github.com/lefttosolve2/open-math-agents/pull/170874) give separate information about the same source problem.
