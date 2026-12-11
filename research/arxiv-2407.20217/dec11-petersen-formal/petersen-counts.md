# How many outages can the Petersen backbone survive?

Among the 455 possible sets of three link outages, 445 keep all ten junctions connected. Among the 5,005 six-outage sets, 2,000 do. The full count below treats the fifteen links as labeled and each failure as a complete link outage.

| Deleted links | All-terminal connected outcomes |
| ---: | ---: |
| 0 | 1 |
| 1 | 15 |
| 2 | 105 |
| 3 | 445 |
| 4 | 1,230 |
| 5 | 2,172 |
| 6 | 2,000 |
| 7–15 | 0 |

For independent links with common survival probability $p$, multiply each entry $c_k$ by $p^{15-k}(1-p)^k$ and sum. The coefficient for six outages also counts spanning trees, since exactly nine links then connect ten junctions.

The Lean statement uses the original outer pentagon, inner pentagram and spokes, with the same endpoint function and edge labels as the project. It counts finite sets of deleted links whose surviving edges leave every pair of vertices mutually reachable. One bit per deletion set lets the checker propagate reachability for 32,768 networks at once. Lean proves each marked vertex has a surviving path from the root, then verifies that no surviving edge crosses from the marked side to the unmarked side. The two properties certify the result for every subset. A separate proof identifies the histogram with the cardinalities of the actual finite sets. [Lean theorem](PetersenCounts.lean)

Run `bash check_petersen.sh` in this directory with the pinned mathlib project. The finite computations use Lean kernel reduction. The separate command `python replay_petersen.py` explores each graph using an adjacency list and confirms all 5,968 connected cases. [Lean replay](check_petersen.sh) · [Independent graph traversal](replay_petersen.py)
