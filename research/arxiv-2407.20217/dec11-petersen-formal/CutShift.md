# Reducing all-terminal failure tests to at most fifteen links

Consider a connected network with $n$ terminals and $n+5$ labeled links that
stays connected after any single link failure. A planner testing a long list
of outage scenarios can precompute a much smaller graph. The same test works
when neighboring links tend to fail together, since it checks individual
failure sets without assuming independent or equally likely failures.

## Testing an outage

Two distinct labels are in the same series class if losing both disconnects
the network. Keep the least label of each class, counting a singleton as its
own class. Contract all other links. The contracted links form a forest, and
the remaining graph has at most ten vertices and fifteen links. It stays
connected after any two retained links fail.

1. If a failure set contains two links in one class, report disconnection.
2. Otherwise, mark the representative of each affected class as failed.
3. Test connectivity on the contracted graph with those representatives removed.

[CutShift.compress](CutShiftCompression.lean) proves the result for every
failure set. [CutShift.project_failures](CutShiftFailures.lean) justifies
moving each failure to its representative. [CutShift.core_bound](CutShiftCore.lean)
proves the size bound. Each contraction removes exactly one vertex and one
link. With more than one vertex, every remaining vertex touches at least
three distinct links, giving the bound by counting incidences. The one-vertex
case allows loops.

## Arranging the original links in chains

[CutShift.normalize](CutShiftChains.lean) gives a second result valid at any
link budget. It reorganizes a bridgeless multigraph so that each series class
forms a chain with degree-two interior junctions. It preserves all link labels,
the terminal count and exactly which working sets connect all terminals.
For each class, the proof attaches each successive label in sorted order
to its predecessor. [CutShift.consolidate](CutShiftMove.lean) verifies the
individual moves. This formalizes the two-edge-cut reduction in the proof
of [Landgren and Steif, Theorem 5.2](https://arxiv.org/html/2407.20217v2#S5.SS2).

These results do not yet construct a cubic expansion or establish that an
optimal physical network is a balanced Petersen subdivision.

Run `bash check_module.sh CutShiftChains CutShiftCompression` from this
directory in the project Lean environment. Both main theorems print their
axioms when compiled.
