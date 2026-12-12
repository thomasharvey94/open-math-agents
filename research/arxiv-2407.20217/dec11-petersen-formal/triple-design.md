# Choosing between layouts that tie on two failures

A planner wants the greatest number of safe maintenance pairs. If two layouts tie, which one can tolerate more three-link outages? Assume undirected links between sites, with loops and parallel links allowed. Removing a set is safe when every site remains connected. All other links are working.

With $n\ge 10$ sites and $m=n+5$ links, a single Petersen layout attains both objectives in this order. The bound on triples applies **among layouts already maximizing the safe pair count**. Some different networks can tie on both measures.

| Sites | Links | Maximum safe pairs | Maximum safe triples among pair winners |
|---:|---:|---:|---:|
| 10 | 15 | 105 | 445 |
| 15 | 20 | 185 | 1,030 |
| 25 | 30 | 420 | 3,560 |
| 33 | 38 | 672 | 7,180 |
| 38 | 43 | 862 | 10,452 |
| 100 | 105 | 5,145 | 152,635 |

The [pair theorem](pair-design.md) and [joint theorem](TripleDesign.lean) quantify over all connected labeled multigraphs of the specified size. No restrictions on how links are assigned to endpoints are imposed. Fixed routes, link costs and site failures would need a separate model.

## Reproduce the 33-site example

```sh
python outage_core.py --triple-benchmark 33 --emit-input > network.json
python outage_core.py --file network.json --p 0.99996
python check_outage_core.py
```

The benchmark has eight long corridors with three links each. All seven shorter corridors have two. In the example generated above, five longer corridors are spokes, two are disjoint outer edges and one is an inner edge. By comparison, putting the longer corridors on all five outer edges and three spokes leaves the pair count at 672 but reduces the safe triples from 7,180 to 7,167. The [tests](check_outage_core.py) check that difference and cover all fifteen budget remainders at three different scales.

At common independent survival probability $p=0.99996$, the exact sufficient tests certify that this layout beats every design losing either comparison. At $p=0.9993$, only the comparison against lower pair counts passes. The tests give no ranking among designs tying on both counts. They are conservative and can be inconclusive at rates where the same layout still wins.

## How to lay out the links

Write $m=15q+r$ with $0\le r<15$. Start from the ten Petersen junctions and their fifteen corridors. Subdivide each corridor into $q$ links, adding one more link to each of $r$ corridors. Every intermediate site is a terminal. Use the following choice of longer corridors.

* For zero through four extras, select that many spokes.
* For five through nine, select all spokes and add the first $r-5$ elements of this list of disjoint edges, using junction numbers 0 through 9. The list is 0–1, 2–3, 5–7, 6–8.
* For ten through fourteen, select all ten non-spokes and add $r-10$ spokes.

Every junction then meets either $d=\lfloor 2r/10\rfloor$ or $d+1$ longer corridors. The same placement is encoded in [PetersenStars.lean](PetersenStars.lean) and the [calculator](outage_core.py).

## Why the rule is optimal

The pair theorem forces fifteen series classes of balanced sizes. [RegularCore](RegularCore.lean) proves that the contracted network has ten vertices with three incident labels each. Each label occurs at two vertices. The ten sets of labels incident to the vertices are different, and removing any one such set disconnects the network.

One failure in each of three distinct classes gives
$$T=\sum_{j=0}^3\binom rj\binom{15-r}{3-j}(q+1)^j q^{3-j}$$
possible triples before removing the disconnecting ones. [TripleTotal](TripleTotal.lean) computes six times this number with the integer Newton identity. At a junction with $j$ long corridors the unavoidable loss is $f(j)=q^{3-j}(q+1)^j$. Because its successive differences increase, the sum of these losses is smallest when the ten loads differ by at most one. [TripleCost](TripleCost.lean) proves this via a supporting line and [TripleUpper](TripleUpper.lean) subtracts the distinct cuts. With $a=2r-10d$, the sharp upper bound is
$$T-(10-a)f(d)-a f(d+1).$$

The Petersen graph has exactly 445 successful three-corridor deletions among 455 possibilities. [TripleWitness](TripleWitness.lean) accounts for all ten lost triples by the vertex cuts, verifies the load distribution and constructs the labeled network.

For independent equally reliable links, let $C_k$ be the benchmark's safe counts. [TripleThreshold](TripleThreshold.lean) certifies dominance over every pair tie with fewer safe triples when $\sum_{k=4}^6 (\binom mk-C_k)((1-p)/p)^{k-3}<1$. The [joint theorem](TripleDesign.lean) combines this with the pair test and proves a single interval near $p=1$ works against all layouts losing at either stage. The interval need not be maximal.

Replay in the pinned environment with `bash check_module.sh TripleDesign`. The Lean proof uses the existing kernel-checked Petersen counts. Its only axioms are propositional extensionality, classical choice and quotient soundness. The Python implementation is checked independently. The wider conjecture for all survival rates still has open formal steps.
