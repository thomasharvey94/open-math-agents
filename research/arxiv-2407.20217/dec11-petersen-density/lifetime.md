# Maximizing connected operating time

A planner who values **the number of hours all sites stay connected before a mission ends** can use a single layout at every mission horizon. For each physical-link budget, choose the design that wins while individual links have high survival probability. This rule holds when links have independent, identically distributed permanent failure times and their common failure rate is constant or increases with age. It also allows any nonnegative discount on operating hours that decreases with time. Sites remain operational throughout, and links receive no repairs during the mission.

For example, with **six sites, eleven links, and mean individual link life 1,000 hours** under exponential failures, the best network stays connected for **790.152 hours on average**. Its main competitor gives **789.430 hours**. With sixteen sites and 21 links those figures become **293.181** and **293.089 hours**. The engineering distinction is real but small in these examples. A planner who only needs the network connected at a particular late deadline can prefer the other layout. [Endpoint choices](frontier.md) · [Six-site designs](../dec11-six-terminal/README.md)

## Exponential lifetimes

For $m\ge7$, let $C_k$ count the connected outcomes after $k$ failed links and let $p(t)=\exp(-\lambda t)$. The lifetime $T$ is the first time all-site connectivity is lost. Permanent failures make disconnection irreversible. Integrate the survival probability over time, put $p=e^{-\lambda t}$, and evaluate the integer beta integral:

$$
\lambda\,\mathbb E[T]=\sum_{k=0}^6 C_k\int_0^1p^{m-k-1}(1-p)^k\,dp
=\sum_{k=0}^6\frac{C_k}{(m-k)\binom m k}.
$$

This also follows from the random failure ordering: after $k$ failures the connected fraction is $C_k/\binom m k$, and the expected time until the next failure is $1/((m-k)\lambda)$. At $m=6$ there is just one site; its connectivity lasts indefinitely under this model.

Only the two-template rows need a comparison. Let $d_k$ be the high-survival template's counts minus its competitor's. Multiply the difference of the scaled means by the positive falling product $m(m-1)\cdots(m-6)$. The result is

$$\sum_{k=0}^6 k!\,d_k\prod_{j=k+1}^6(m-j).$$

It is a polynomial of degree at most six in $q=\lfloor m/15\rfloor$ for each residue. Substitution of the [frontier coefficients](frontier.json) gives the following exact Newton coefficients for $q=1,2,\ldots$, omitting the two final zeros. Their positivity proves the high-survival template has a strictly longer mean life for every positive scale.

| Residue | Coefficients of $\binom{q-1}{j}$ for $j=0,\ldots,4$ |
|---:|---|
| 5 | 100080, 1853040, 6270000, 7465320, 2948400 |
| 6 | 53640, 860040, 2908260, 3494340, 1393200 |
| 7 | 175344, 2288232, 6940368, 7776720, 2948400 |
| 9 | 321840, 2085444, 4616856, 4241700, 1393200 |

At eleven links, direct substitution of the two six-site vectors gives the reported comparison. For every other budget the single reliability winner also maximizes the mean. Run `python lifetime.py 21 --link-mean 1000 --audit` to reproduce the choices and the exact polynomial checks. [Calculator](lifetime.py)

## Finite horizons and increasing failure rates

Measure time first in units of cumulative hazard, $s$. Let $D(s)=R_A(e^{-s})-R_B(e^{-s})$, with $A$ the high-survival layout. At a switching budget the [exact phase calculation](frontier.md) and the [eleven-link comparison](../dec11-six-terminal/README.md) show that $D$ begins positive and changes sign only once, from positive to negative. The exponential calculation above gives $\int_0^\infty D(s)\,ds>0$. Therefore every partial integral $\int_0^b D(s)\,ds$ is nonnegative: it increases up to the crossing and then decreases towards a positive total.

More generally, multiply by any nonnegative nonincreasing integrable weight on the time interval under consideration (locally integrable suffices whenever the weighted integrals exist). Up to the crossing the integrand is nonnegative. Across the crossing $c$, the positive part receives at least weight $w(c)$ and the negative part receives at most $w(c)$. Thus the weighted integral through any horizon is at least $w(c)\int_0^b D(s)\,ds\ge0$ if $b>c$.

Suppose the individual link survival function is $p(t)=e^{-H(t)}$, with absolutely continuous, strictly increasing cumulative hazard and a positive, nondecreasing hazard $h=H'$ on positive times for which the change of variables applies. Substituting $s=H(t)$ weights each unit of cumulative hazard by $1/h(H^{-1}(s))$, a nonincreasing function. An additional nonnegative nonincreasing time discount remains nonincreasing after this substitution. Consequently the same high-survival layout maximizes expected connected operating time up to **every** deadline. Exponential lifetimes and Weibull lifetimes with shape parameter at least one are examples. Other competing topologies are dominated by one fixed frontier layout as proved in the [structural result](../dec11-reliability-result/README.md), so comparing the two templates suffices globally.
