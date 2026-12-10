# How many vehicles from one approach could have reached a given exit?

Forty vehicles enter on roads A and B, 24 from A. At the far end 22 leave east and 18 west. If they share one intermediate road, **anywhere from 6 to 22 vehicles from A** could have left east, even with every aggregate turn count known. If two parallel intermediate roads have the measured turn volumes below, the sharp interval becomes **11 to 19**. A traffic analyst can use these limits when deciding whether the available counters can support a claimed origin–destination volume.

| Observed turns | Middle road M | Middle road N |
|---|---:|---:|
| From A | 17 | 7 |
| From B | 9 | 7 |
| To east | 20 | 2 |
| To west | 6 | 12 |

The largest A-to-east flow uses up to 17 vehicles via M and 2 via N. At most 6 A vehicles can go west via M and 7 via N, so at least 24−13 must go east. The replay constructs full vehicle routes at every integer in both intervals. No license plates, identifiers or location traces enter the calculation.

## Two cut certificates and a route witness

Fix a finite time-expanded acyclic network with start node s, end node t and an integer flow F conserving vehicle counts elsewhere. Separate starts and ends by time and road as needed. A trip traverses at least one road. Specify a group A of start arcs and a group B of end arcs. Let q be the total flow entering via A. For any collection D of end arcs, compute M(D) by taking F as edge capacities, retaining only A at the source and D at the sink, and finding a maximum flow. Then the sharp interval for the number of A-to-B trips across all path decompositions of F is

$$[q-M(B^c),\ M(B)].$$

For the upper endpoint any identified trips give a feasible flow in the restricted network. Conversely, take an integral maximum flow there. Subtract it from F. Both the marked flow and the nonnegative residual are acyclic conserved flows, so each splits into complete paths. The maximum is attained and a minimum cut certifies its value. Apply the same argument to the complementary set of exits to attain the lower endpoint.

Every intermediate integer k is attainable too. Route all q marked vehicles, splitting the terminal arcs into two groups with new exit capacities k and q−k. A linear interpolation of the marked parts of the two endpoint decompositions is feasible for these capacities with value q. Integral maximum flow gives a whole-vehicle solution of the same value. Decompose it and the residual. This also gives a direct feasibility test for a proposed count.

These limits condition on the complete aggregate flow, including any inferred adjacent-time transitions. If the available sensors reported only per-road occupancy, several aggregate flows may fit. Apply the calculation to each candidate as appropriate. In both examples the data specify the turns, yet the origin–destination count remains only partially identified. The [NetworkX replay](od_range.py) checks the cut values, reconstructs every individual edge total from the routes, and compares the algorithm with independent exhaustive enumeration on 150 small networks. [Original problem and previous approaches](https://mathoverflow.net/questions/220736)
