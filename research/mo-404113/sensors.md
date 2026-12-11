# Placing sensors on a 1 km transect, including after device failures

For an exponential Gaussian field with 200 m correlation length, **26 exact point sensors** are necessary and sufficient to keep prediction variance everywhere below or equal to 10% of the prior variance. To guarantee the same accuracy after **any one device failure requires 52**. All 52 sensors can occupy distinct positions at least ten metres apart. This is a physical placement criterion for a field with known mean. The [Karhunen–Loève calculation](KL.md) addresses a different decision, how many ideal spatial modes to retain for an *integrated* error target.

## From conditional variance to allowed gaps

Let the covariance be $\sigma^2 e^{-|x-y|/\rho}$ on $[0,L]$, with exact observations. On either side of a prediction point the closest observed sensor separates it from more distant sensors on that side. This follows directly from $K(x,z)=K(x,y)K(y,z)/\sigma^2$ for $x\le y\le z$ and Gaussian conditioning. Beyond the outermost sensor at distance $d$, the residual fraction of variance is $1-e^{-2d/\rho}$. In an interior gap $g$, let $a$ and $b$ be the correlations to the two endpoints. Inverting the two-by-two covariance gives $(1-a^2)(1-b^2)/(1-a^2b^2)$. The maximum over that gap is $(1-ab)/(1+ab)$, attained at its midpoint; subtracting the general expression gives $(a-b)^2/(1-a^2b^2)$.

Thus a target fraction $0<\tau<1$ permits the following endpoint distance and interior separation:

$$B=-\tfrac12\rho\log(1-\tau),\qquad G=\rho\log[(1+\tau)/(1-\tau)].$$

Here $B=10.53605\ldots$ m and $G=40.13413\ldots$ m. With at least one sensor, the minimum number of locations is $m=1+\max(0,\lceil(L-2B)/G\rceil)$. Every feasible layout has $L\le2B+(m-1)G$; conversely the allowed two end lengths and the $m-1$ allowed interior lengths can realize any total up to this amount.

## Protection against arbitrary losses

Suppose up to $f$ positions may be erased, with $r=f+1$. List the planned sensor positions in nondecreasing order, allowing more than one device at a location. The first $r$ devices must be within $B$ of the left endpoint and the last $r$ within $B$ of the right endpoint. Any pair $r$ indices apart must be separated by at most $G$, since its $r-1$ intervening devices could fail. These conditions also suffice. Any pair of neighbors after erasure was at most $r$ indices apart; shorter gaps are bounded as well by extending them to an $r$-step gap whenever there are more than $r$ devices. With exactly $r$ devices, the condition at both ends already bounds a shorter gap by $B\le G$.

Write the number of devices as $N=rk+t$, $0\le t<r$, with $k\ge1$. In zero-based indexing, start at device $t$, advance $r$ indices $k-1$ times and finish at $N-r$. The first belongs to the protected left group and the last to the protected right group. Therefore $L\le2B+(k-1)G$, and $k\ge m$. At least **$(f+1)m$ devices** are necessary. Putting $r$ devices at each of $m$ feasible locations attains that count against arbitrary individual device failures. Coverage against loss of an entire site is a separate design criterion.

For the 1 km example, even $2B+24G<1000$ while $2B+25G>1000$. For a design with 52 distinct devices, place a pair at $39.6j$ and $39.6j+10$ metres for $j=0,\ldots,25$. The surviving end margins are at most 10 m and the surviving gaps at most 39.6 m after any single failure. The result describes pointwise conditional variance for this covariance, without observation noise.

The [Lean lemmas](SensorCover.lean) verify the midpoint identity and the general counting inequality. The [replay](sensors.py) brackets both logarithms with rational bounds, removes each device in turn and verifies the distinct-location fixture. It separately compares the local formulas with direct covariance-matrix conditioning. Existing work treats several optimal prediction criteria for Ornstein–Uhlenbeck processes. [Optimal designs for predicting a stochastic process](https://docs.lib.purdue.edu/dissertations/AAI3043760/)
