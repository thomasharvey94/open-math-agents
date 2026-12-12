# How many pairs of links can be taken offline together?

Suppose every site must remain reachable during maintenance. There are $n\ge10$ sites and $m=n+5$ undirected physical links. Link labels are distinct, but endpoints can coincide and repeated links are allowed. Count a pair as safe if taking just those two links offline leaves every site connected.

Write $m=15q+r$ with $0\le r<15$. The largest possible number of safe unordered pairs over **all connected layouts** is

$$105q^2+14qr+\binom r2.$$

A balanced Petersen subdivision attains the bound. Equality holds precisely when there are no bridges and the links split into fifteen series classes of sizes $q$ and $q+1$. In a bridgeless network, two distinct links belong to one series class if losing both disconnects the network. The safe pairs are exactly the pairs from distinct classes. Several different backbones can tie. This result does not determine the most reliable design at every survival probability.

For 33 sites and 38 links, at most **672 of 703 pairs** are safe. The example uses eight classes of three links and seven of two. Taking links `0.0` and `0.1` down together isolates a site. Taking `0.0` and `1.0` down instead keeps everyone connected. These tests assume all other links work. The [maintenance calculator](../dec11-petersen-density/maintenance.md) also considers background failures.

## Using the tool

```sh
python outage_core.py --benchmark 33 --emit-input > sample.json
python outage_core.py --file sample.json --p 0.9993
python check_outage_core.py
```

Use a JSON object with a site count `sites`, a map `links` from arbitrary unique link names to two site numbers starting at zero, and optionally `outages`, a list of lists of failed link names. The input can include parallel links, loops and bridges. A benchmark generates one balanced example. The placement of extra links need not maximize reliability among ties.

For the 33-site example the numbers of surviving configurations for zero through six failures are 1, 38, 672, 7,180, 49,945, 221,594 and 511,500. Larger outages always disconnect. For independent links each surviving with probability 0.9993 this gives about 99.998476% availability. The exact test below certifies that it beats **every** design with fewer than 672 safe pairs at that rate. At 0.999 the same sufficient test is inconclusive.

### Guarantees in Lean

1. [CorePolynomial](CorePolynomial.lean) applies the [series-class reduction](CutShift.md) to an arbitrary bridgeless multigraph. There are at most fifteen classes. The connected failure count at size $k$ is the sum over survivable sets of $k$ classes of the product of the class sizes. Only seven coefficients are needed. Each physical terminal, including every intermediate site, must stay connected.
2. [PairBound](PairBound.lean) proves an exact integer identity. Twice the shortfall equals $(15-s)q(q+1)+\sum_i(x_i-q)(x_i-q-1)$, where $s$ is the number of classes and $x_i$ are their sizes. Every term is nonnegative. [PhysicalPairs](PhysicalPairs.lean) also rules out bridges by constructing a repair that strictly increases the safe-pair count. [SharpPairs](SharpPairs.lean) constructs an optimizer and proves the equality criterion.
3. [PairThreshold](PairThreshold.lean) and [RareDesign](RareDesign.lean) give one interval near perfect survival that works against all networks missing the pair bound at a fixed size. Given a bridgeless benchmark with connected counts $C_k$ and $0<p<1$, it beats every layout with fewer safe pairs whenever
$$\sum_{k=3}^6 (\binom{m}{k}-C_k)((1-p)/p)^{k-2}<1.$$
Even one additional safe pair then outweighs the largest possible losses at higher failure counts. No independence assumption is needed for testing a specified pair. Independence and equal survival probabilities enter the reliability comparison.

Run `bash check_module.sh RareDesign` with the pinned Lean environment. The structural context is [Landgren and Steif, §§2 and 5](https://arxiv.org/html/2407.20217v2#S5). The proof above works directly with the physical graph and does not require a cubic expansion or the full Petersen conjecture.

### What equality implies for the original problem

[CubicCore](CubicCore.lean) reindexes a full quotient on the ten vertex labels and fifteen edge labels required by the proposed reduction. It verifies degree three at each junction and connectivity after any two failed routes. [CubicProfile](CubicProfile.lean) gives a positive balanced representative for every network attaining the pair bound. The representative has the same counts at every failure size. In particular, every reliability optimizer sufficiently close to perfect link survival admits such a representative, and the resulting polynomial identity holds for every real input. Run `bash check_module.sh CubicProfile` to replay it.

This does not identify the representative as Petersen, recover the original physical labeling from its polynomial, or prove the entire all-probability reduction.

### Calculator and validation

The [Python tool](outage_core.py) uses a separate algorithm. A spanning tree leaves six extra edges. Each defines a fundamental cycle. A link gets a six-bit vector recording its membership in those cycles. Zero vectors are bridges. Equal nonzero vectors form series classes. A failed set disconnects precisely when the vectors are linearly dependent over the two-element field. Indeed, a dependency is a nonempty subset of the failed links meeting every cycle evenly. Assigning site colors by the parity of that subset along tree paths identifies the subset as a cut, and conversely every cut meets every cycle evenly.

The calculator groups identical vectors and tests at most $\sum_{k=0}^6\binom{15}k=9,949$ sets of representatives, regardless of how many intermediate sites there are. Probabilities and the threshold comparison use integer arithmetic before rounding for display. [Independent tests](check_outage_core.py) checked 425,664 individual failure patterns by graph traversal on 52 networks and tested balanced examples through 100,000 sites. The calculator itself is outside the Lean proof.
