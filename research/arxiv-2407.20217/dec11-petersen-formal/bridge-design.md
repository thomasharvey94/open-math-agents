# Rerouting single points of failure

A lab planner can reassign the endpoints of a fixed inventory of labeled links. Which change improves the chance that all terminals stay connected? The model allows loops and parallel links. It assumes undirected links and working sites. Physical labels keep their failure law after a move. Distance, placement constraints, cost and changes to shared risks must be assessed separately.

A bridge is a link whose loss alone disconnects the network. Choose a bridge e from u to v and a nonbridge f. Identify u with v on all other links. Reuse u as a midpoint on the old route of f, with e and f now forming the two segments. This preserves the numbers of sites and links. It can alter multiple endpoints.

## An example with identical individual survival rates

The inputs describe synthetic failures on the same six-site network. The square has a diagonal and two pendant links x and y. Their survival probabilities are 96% and 97%. The two models give each of the seven links exactly the same individual survival probability.

| Failure model | Original availability | Best single move | After one move | After both bridges use the best shared host |
|---|---:|---|---:|---:|
| [Independent](bridge-independent.json) | 92.542% | x onto c or d | 96.165% | 98.855% |
| [Joint scenarios](bridge-joint.json) | 93% | y onto a, b or cross | 96% | 96% |

In the joint example, x fails only when a and b both fail. Those two failures already isolate site 1. Every move of x therefore gains zero. By moving y onto a instead, all three of the hundred observations with y and d down become successful. Assuming independence would have picked the wrong bridge.

Run these commands from this directory with Python 3.10 or later.

```sh
python bridge_planner.py bridge-independent.json
python bridge_planner.py bridge-joint.json
python check_bridge.py
```

Use consecutive site numbers starting at zero and unique link names. Supply either independent survival probabilities or scenarios with failed labels and nonnegative frequencies. Frequencies are normalized by their total. Output fractions are exact. Ties sort by label. The first layout in each ranking is included. Empty rankings mean no eligible pair exists. The shared-host ranking covers assigning all bridges to one nonbridge. It makes no optimality claim for splitting bridges between hosts or for unrestricted redesign.

## What Lean proves

* [SpanningLinks](SpanningLinks.lean) and [BridgeGain](BridgeGain.lean) show that a connected network with at least as many links as sites always has an eligible host. A bridge move preserves every successful physical state and strictly improves reliability for every interior common survival probability. This rules out bridges in both size ranges of the proposed reduction. See also [Landgren and Steif, §2](https://arxiv.org/html/2407.20217v2#S2) for the bridge principle.
* [Network.rescued](BridgeStates.lean) characterizes the gain. The bridge must fail, the host must work, and the original graph must work when those two statuses are exchanged. This test applies to any joint law.
* [Network.exact_gain](BridgeFormula.lean) gives the independent gain as $(1-p_e)p_f A(G;e=1,f=0)$, where the last factor is the original availability with those two links forced on and off respectively. It includes zero and unit survival.
* [Network.best_move](BridgeRanking.lean) separates the two decisions for independent positive survival probabilities. Choose a bridge with minimum survival. Choose a nonbridge maximizing $p_f A(G;f=0)$. The gain is that score times $(1-p_e)/p_e$. By the sensitivity identity the score is $p_f(A(G)-p_f I_f)$, where $I_f$ is the difference between forcing f up and forcing f down. At equal interior rates, choose a host of minimum importance.
* [BridgeRemoval](BridgeRemoval.lean) removes all bridges without losing any old successful state. [Network.shared_host](BridgeBatch.lean) gives the exact gain for moving any subset of bridges onto one host, under **any** joint law. Add the individual gains evaluated on the original network. These rescued states are disjoint because they each require exactly one original bridge to be down. No extra state with multiple bridge failures becomes successful for this policy.

Run `bash check_module.sh BridgeRanking BridgeBatch` in the pinned Lean environment. The Python calculator is separate from the proof. For independent failures it contracts all bridges, then uses forward and backward passes over partitions of the sites to obtain all forced-down scores. It uses products excluding the moved bridge to handle zero survival. The partition count can grow quickly. Use small networks. The test harness enumerates physical failure states separately, checking reachability by graph traversal after each design change. On 282 inputs it checks 173,792 candidate-state pairs, including loops, repeated endpoints, perfect links, certain failures and correlated scenarios.
