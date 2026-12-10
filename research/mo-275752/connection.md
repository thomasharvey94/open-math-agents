# A sharp survey-loss bound from marginal response rates

Suppose 100 respondents have centered, jointly Gaussian measurements with unit marginal variances and a positive-definite covariance matrix $C$. Respondent $i=0,\ldots,99$ answers with probability $p_i=(99+4i)/990$, ranging from 10% to 50%. Participation can be arbitrarily dependent across respondents. The whole response mask is independent of the measurements. The predictor knows the covariance and uses the conditional mean of the total given the mask and the observed measurements.

Over all such response laws and covariances, **the supremum of the expected squared error in the total is 5,000**. For the mean, divide by $100^2$, giving **0.5**. A survey planner with only these participation rates and variance information can use this worst-case value. A particular dependence model or covariance can give a smaller risk.

## From a mask to a predictor bound

Write $T=\sum_j X_j$, $v=\operatorname{Var}(T)=\sum_{ij} C_{ij}$ and $c_i=\operatorname{Cov}(X_i,T)=\sum_j C_{ij}$. For a given mask, the observed part of the total is known. The conditional variance of the total therefore equals the conditional variance of its missing part. The original problem's `maskRisk` computes this variance by taking the Schur complement of the observed covariance block. [Upstream statement and definitions](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-275752.lean) · [Kay0k1's upstream proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-275752.lean)

For every vector $x$ whose missing-coordinate weights are one, the residual $x^\top X$ equals the total minus a linear predictor constructed from observed coordinates. The Schur complement gives $0\le\mathrm{maskRisk}\le x^\top Cx$. Taking all weights equal to one gives the unconditional bound $v$. When $i$ responds, using the predictor $c_i X_i$ gives the tighter bound $v-c_i^2$ by unit marginal variance. These inequalities hold separately for every mask.

`RobustConnection.actual_grid_risk` applies these inequalities to the marginal argument in `MaskRobust.weighted_grid_risk`. The resulting squared-error bound for the total is $5000-(10000-v)^2/20000$. In particular the risk is at most 5,000 for every admissible covariance and mask law.

## A family approaching the bound

Draw $w$ uniformly from the integers 0 through 989. Respondent $i$ answers precisely when $w<99+4i$. This nested response law realizes every required marginal exactly. For the 495 outcomes $w\ge495$, nobody answers.

For $0<\varepsilon\le1$ choose $C_\varepsilon=(1-\varepsilon)\mathbf1\mathbf1^\top+\varepsilon I$. It has unit diagonal and is positive definite. The unconditional variance of the total is $10000-9900\varepsilon$, which is also the full loss when nobody answers. Every other mask has nonnegative loss. Consequently the expected squared error is at least $5000-4950\varepsilon$. Letting $\varepsilon$ decrease to zero proves the upper bound is sharp within positive-definite covariances. For example, $\varepsilon=0.001$ already guarantees a total risk of at least 4995.05.

The Lean theorem `RobustConnection.sharp` expresses sharpness as the least upper bound of the set of risks. Its finite outcome representation covers all random mask laws because the set of masks is finite. The Lean result concerns the covariance expression under the stated constraints. The probabilistic interpretation uses the Gaussian conditional-variance formula and independent masking. Informative nonresponse would require a model for how participation depends on the measured values.
