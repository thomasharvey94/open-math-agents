# Designing a network whose intermediate stations must stay connected

Suppose a telemetry network has six original stations and eleven corridors. Ten ordinary corridors each contain four physical links. One longer corridor contains eight. Every intermediate repeater must remain connected to every station. At independent link survival 90%, **profile 1** maximizes the probability of meeting that requirement, with 42.15419% all-terminal reliability. An engineer optimizing only for connectivity of the original six stations would select profile 5.

## Reduction to the six-station network

Each corridor is a simple path between its original endpoints. Its intermediate vertices belong to that corridor alone and have no side links. Vertices remain operational. Physical link states are independent during the specified observation period. Parallel corridors between the same two original stations are allowed. An isolated local outage can disconnect intermediate repeaters even while all the original stations remain connected.

* Two or more breaks in a corridor isolate a nonempty group of internal vertices between consecutive breaks. All-terminal connectivity then fails.
* One break leaves every intermediate vertex attached to one end or the other, but that corridor cannot connect its two original endpoints.
* An intact corridor does connect its endpoints. Thus all terminals are connected precisely when every corridor has at most one break and the intact corridors connect all original stations.

For an edge-disjoint corridor $e$ with individual link survival probabilities $0<h_i<1$, let $I_e$ be the probability of staying intact, $J_e$ of having exactly one break and $G_e$ of having at most one break. Define $u_e$ as its conditional probability of staying intact given at most one break. Directly summing the disjoint choices for the broken link gives

$$
I_e=\prod_i h_i,\quad J_e=I_e\sum_i\frac{1-h_i}{h_i},
\qquad G_e=I_e+J_e,\quad
u_e=\frac{I_e}{G_e}=\frac{1}{1+\sum_i(1-h_i)/h_i}.
$$

Conditioning every corridor this way preserves independence between corridors. If $\mathcal C$ is the family of connected spanning edge subsets of the original network, the all-terminal reliability of the expanded network is

$$
\sum_{A\in\mathcal C}\prod_{e\in A}I_e\prod_{e\notin A}J_e
=\left(\prod_e G_e\right)
\sum_{A\in\mathcal C}\prod_{e\in A}u_e\prod_{e\notin A}(1-u_e).
$$

For a corridor with $L\ge1$ identical links of survival $h$, these quantities reduce to

$$G_L=h^{L-1}\big(h+L(1-h)\big),\qquad
u_L=\frac{h}{h+L(1-h)}.$$

For ten ordinary corridors of length $L$ and one marked corridor of length $S$, the all-terminal reliability of skeleton $i$ is therefore **$G_L^{10}G_S R_i(u_L,u_S)$**. The prefactor is positive and identical across the competing layouts. Every optimal skeleton for the original exceptional-link decision table remains optimal throughout this prescribed subdivision family. Both $L$ and $S$ may be any positive integer. The result does not compare layouts with different subdivision budgets, additional branching stations, or shared link failures.

Heterogeneous physical links work as well. The decision table applies whenever all ten ordinary corridors have the same effective survival and the prefactor stays fixed across competing designs. The marked corridor may have a different effective survival. A fixed set of eleven corridors with differing ordinary effective survivals instead uses the full multivariate subset sum above.

## A design change shared by every doubled-length family

Let $S=2L$ and let every physical segment have common survival $h$. Set $p=u_L$. The exceptional survival is $q=p/(2-p)$, strictly below $p$ for $0<p<1$. Substitution in the decision table gives exactly one change of the optimal design:

| Physical link survival | An optimal skeleton |
| --- | --- |
| $h<2L/(1+2L)$ | Profile 5 |
| $h=2L/(1+2L)$ | Profiles 1 and 5 tie |
| $h>2L/(1+2L)$ | Profile 1 |

Indeed, at $q=p/(2-p)$, the sign of $q_1(p)-q$ is the sign of $p(3-2p)(2-3p)$. It changes at $p=2/3$, equivalent to $h=2L/(1+2L)$. The sign accounts for the change even when the lower-$p$ portion of the general decision table has only two eligible profiles.

In the 4-link and 8-link example the resulting network has 48 links and 43 terminals. The crossover occurs exactly at $h=8/9$.

| Per-link survival | Effective ordinary / marked survival | All-terminal winner | All-terminal reliability | Original-stations-only winner |
| --- | --- | --- | ---: | --- |
| $22/25$ | $11/17,\ 11/23$ | 5 | 29.003535% | 5 |
| $8/9$ | $2/3,\ 1/2$ | 1 and 5 | 34.512574% | 5 |
| $9/10$ | $9/13,\ 9/17$ | 1 | 42.154193% | 5 |

When only the six original stations need service, each corridor carries through-traffic with probability $h^L$ or $h^S$. At $h=0.9$, applying that different objective to choose profile 5 would cost 0.006436 percentage points of all-terminal reliability. The example assumes identical independent segment reliabilities across the observation window. [Eight network profiles](profiles.json) · [Decision table](UpgradeDecision.lean)

## Verification

The exact rational replay enumerates every physical-link state of three small networks with distinct local reliabilities, a bridge, parallel corridors and a disconnected skeleton. It repeats the physical-state check for all eight six-station profiles with one extra station on the marked corridor. It checks the switch below, at and above the crossover for each $L=1,\ldots,12$, and reproduces the table above. Run `python series.py`. [Exact replay](series.py)

Lean verifies the arbitrary-link one-break identity, the homogeneous effective survival, the factorization for any collection of spanning subsets, and the doubled-route design switch for every positive length. The graph argument identifying the connected configurations is given above. The enumeration of possible skeleton signatures is a separate finite check. [Series proof](Series.lean) · [Lean checker](check_series.sh) · [Independent signature enumeration](verify_profiles.py)
