# A survey estimator that does not require the outcome covariance

A survey planner who knows the response design can guarantee mean squared error **at most 0.5 for the population mean**, even without knowing how the outcomes are correlated. The guarantee holds for any centered outcomes with unit marginal variance, including non-Gaussian outcomes, provided participation is independent of their values. The joint response law must be known to construct the weights. Across all designs with the original response probabilities, 0.5 is sharp even if the analyst is given the covariance. [Sharp lower bound](robust.md)

## Build the weights using a flow

Make one node for each person and one for each possible observed set $O$ of positive probability $p_O$. Connect the source to each person with capacity $1/200$. A person can send flow to every set that includes them, with capacity one on each such arc. Connect each set to the sink with capacity $p_O$. A flow of value $1/2$ saturates every person arc.

Such a flow always exists for these marginals. If $T$ is the group of person nodes on the source side of a cut, moving any neighboring set to the sink side costs an arc of capacity one. Otherwise the cut costs at least $(100-|T|)/200+\Pr(O\cap T\ne\varnothing)\ge1/2$. The last inequality is exactly the response-grid coverage inequality from the [Lean proof](MaskRobust.lean). The cut with only the source on its side costs $1/2$. Apply finite max-flow/min-cut. Denote the resulting amounts by $a_{i,O}$.

On observing $O$, report the following **deterministic estimate of the total**, then divide by 100 for the mean:

$$\widehat S(O)=100\sum_{i\in O} (a_{i,O}/p_O)Y_i.$$

Only weights for the realized mask are needed during data collection. Large designs may have an impractically large list of distinct masks. The [example](blind.py) constructs the weights for both a nested design and a staggered design with 990 underlying draws.

## Why it works

For the proof, randomly select person $i$ conditional on $O$ with probability $a_{i,O}/p_O$, leaving the estimate at zero when nobody is selected. Every person is selected with unconditional probability $1/200$. Selection is independent of the outcome vector. Put $S=\sum_iY_i$, $v=E[S^2]$ and $c_i=E[SY_i]$. The squared error of the randomized total estimate, returning $100Y_i$ when $i$ is selected, is

$$v-\frac{200}{200}\sum_i c_i+\frac{10000}{200}\sum_i E[Y_i^2]=5000,$$

since $\sum_i c_i=v$. The deterministic estimate above is the conditional average over this extra random choice for the realized observations. Convexity of squared error can only reduce its risk. The [second Lean proof](BlindRisk.lean) checks the algebra and deterministic bound given a supported allocation. The existence of an allocation follows from the cut argument above. The exact replay separately verifies support, mask capacities, all 100 marginal selection probabilities, and both risks on two correlation models per design.

This orders the decisions explicitly: the planner sees the response design, fixes one estimator, then faces the unknown outcome covariance. The nested-design lower bound still applies to every candidate estimator because on half of surveys nobody responds. No estimate can improve on zero on those surveys when the outcome vector is centered and independent of the mask.
