# Where to put one different link in an eleven-link network

A planner must connect six sites with ten ordinary links and one link of a different type. The endpoints of every link may be chosen freely, and parallel links are allowed. Every site must be reachable from every other site. Eight layouts suffice to make an optimal choice even when all the links experience the same storm. The distinction can affect the decision: in the two-regime example below, choosing from average link survival rates sacrifices 1.043 percentage points of service availability.

## From outage records to layouts

Let $k$ be the number of ordinary links that survive, and $z$ indicate whether the special link survives. Within each $(k,z)$ bin, assume the surviving $k$ ordinary labels are equally likely. The probabilities of the 22 bins can be arbitrary. For a topology, $A_k$ and $B_k$ count the connected outcomes in bin $k$ when the special link is respectively down and up. Divide the applicable count by $\binom{10}{k}$ to obtain a conditional probability. Take its average against the observed or modeled bin probabilities and select the highest scoring layout. The [eight profiles](profiles.json) give endpoint lists as well as counts. A design dominated in all bins cannot improve this maximum. Additional designs may tie in degenerate operating conditions.

The [first enumeration](upgrade.py) covers 1,961,256 labeled ordinary multigraphs and 15 distinct choices of special endpoint pair, or 29,418,840 design choices. Loops can be replaced by a link between different sites without losing any connected outcome. The [independent check](verify_profiles.py) considers 3,711 ordinary graph isomorphism classes and tests the $2^{10}$ ordinary survivor sets directly. It recovers the same 5,063 distinct pairs of signatures. A [partition-based count](profiles.py) uses the connectivity indicator obtained by Möbius inversion on the 203 set partitions of six sites. For each partition with $b$ blocks and $t$ ordinary cross-block links the contribution is $(-1)^{b-1}(b-1)!\binom{10-t}{k}$. When the special link survives, keep only partitions putting its ends in the same block.

## One fixed operating condition

Suppose all links survive independently, ordinary links with probability $p$ and the exceptional link with probability $q$, both strictly between zero and one. Write $t=1-1/\sqrt2$. For $p\le t$, choose profile 5 when $q\le p$ and profile 8 when $q\ge p$. For $p>t$, as $q$ increases the optimal representatives are 5, 1, 4 and 8, switching at

$$\frac{p(5-4p)}{2(2-p^2)},\qquad p,\qquad
\frac{p(2-p)(4p^2-10p+7)}{(p^2-3p+3)(2p^2-6p+5)}.$$

Either adjacent layout works at a switch. Other profiles can tie there. For example at $p=1/2$ the switches are $3/7,1/2,18/35$. [Lean verification of the comparison](UpgradeDecision.lean) · [Symbolic interval check](phase.py)

## Shared operating conditions

Consider a synthetic year with two operating regimes. During 75% of observations the ordinary and special survival rates are 99% and 85%. During the other 25% they are 50% and 80%. Independently sample individual link states conditional on the regime. Profile 8 gives all-site connectivity of 91.1892%. Plugging the two average survival rates into the fixed-condition calculation picks profile 1, whose actual connectivity is 90.1463%. Each of the eight profiles has a rational mixture for which it strictly beats every other profile. [Exact witnesses](regimes.py)

Run `python design.py --regime 3/4 99/100 17/20 --regime 1/4 1/2 4/5` for the topology and exact fraction. The [outage histogram tool](histogram.py) accepts observations as triples of ordinary survivors, special state and count. When observations are independent samples from a common population, a simultaneous Hoeffding comparison bounds the loss from selecting a layout on those same observations. Its built-in examples use synthetic, deterministically rounded frequencies. The [repeater calculation](series.md) extends the decision to corridors whose intermediate stations must also stay connected.
