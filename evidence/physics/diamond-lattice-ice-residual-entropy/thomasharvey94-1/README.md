# Two-sided bounds for residual entropy in cubic ice

The diamond-lattice ice configuration constant per oxygen vertex lies in **[1.5065673671, 1.51241050]**. Its logarithm is the residual entropy per water molecule in units of the Boltzmann constant. The lower endpoint improves the circuit estimate 1.5065072626 by retaining extra configurations where two circuits meet. The upper endpoint improves 1.5124131908 using a more accurate spectral witness on the same 19-cell section. These bounds give independent checks on numerical predictions of orientational disorder in cubic ice. [Earlier circuit calculation](https://github.com/lefttosolve2/open-math-agents/pull/229037) · [Earlier finite-section calculation](https://github.com/lefttosolve2/open-math-agents/pull/228267)

## Circuit weights and marked contacts

Work on a large cubic periodic quotient with \(N\) vertices. Choose independently one of the three pairings of the four incident edges at each vertex, and let \(X\) be the number of resulting unoriented circuits. Each circuit can be oriented in two ways, and each Eulerian orientation is compatible with exactly two pairings per vertex. Double counting gives \(E(D_n)=(3/2)^N\mathbb E[2^X]\).

Expanding \(2^X\) counts subsets of circuits. Retain candidates that are closed edge-simple trails of length at most 26, with cyclic order taken up to rotation and reversal. Distinct trails are compatible when their edges are disjoint. Put \(z_\gamma=3^{-v_\gamma}\), where \(v_\gamma\) is the number of distinct vertices of trail \(\gamma\). Each touched vertex prescribes one whole local pairing, so a compatible set \(I\) occurs with probability \(3^{O(I)}\prod_{\gamma\in I}z_\gamma\), where \(O(I)\) counts vertices common to two different trails of \(I\). A common vertex uses all four edges and belongs to exactly two trails.

Expand \(3^{O(I)}=\prod_{x\text{ common}}(1+2)\), so each marked contact vertex contributes a factor of 2. Keep the terms where the marks form a matching between the trails, and only allow marks joining two simple cycles of length at most 14. In particular, at most one of the shared vertices of a pair is marked. These terms form an ordinary hard-core partition function \(Z_{\rm mix}\) with two kinds of objects. A single trail has activity \(z_\gamma\). A pair of compatible simple cycles \(\gamma,\eta\) with \(r\ge 1\) common vertices has activity \(q_{\gamma,\eta}=2r z_\gamma z_\eta\), summing over the choice of the mark. Two objects are incompatible if their edge sets intersect. Each configuration of these objects, with a mark specified for every pair, gives a unique set of circuits equipped with that matching of marked contacts. Conversely each retained term has a unique decomposition into those objects. Hence \(\mathbb E[2^X]\ge Z_{\rm mix}\). This uses the positive contact expansion in place of an estimate of the mean contact count times \(\log 3\).

## Pressure estimates

For any hard-core gas whose objects have activities \(x_i\), the probability that a set \(U\) of objects is absent is at least \(\prod_{i\in U}(1+x_i)^{-1}\ge\exp(-\sum_{i\in U}x_i)\). Indeed, after deleting \(U\), restoring it while dropping the compatibility constraints on its objects costs at most the product. When an object's activity is varied at rate \(a_i\), its contribution to the derivative of \(\log Z\) is \(a_i\) times the probability of absence of the object and all its incompatible neighbors, as follows by differentiating the partition sum.

Let \(S_l\) be the total unscaled single-trail activity of length \(l\) per vertex, and \(P_L\) the analogous pair activity of total edge length \(L\). The lattice and its cubic quotients are edge transitive. Permuting the four points \(0,e_1,e_2,e_3\) by an affine unimodular map induces an automorphism using its linear part on sublattice \(A\) and its affine action on sublattice \(B\). Translations and negation with exchange of sublattices give vertex transitivity. There are \(2N\) edges, so the activities per edge are
\[
\theta_s=\tfrac12\sum_l lS_l,\qquad \theta_p=\tfrac12\sum_L LP_L.
\]

First scale the singles from zero to full activity, with the pairs absent. For a fixed single trail of length \(l\), its incompatible-neighborhood activity, including itself, is at most \(l\theta_s\). This counts a conflict with \(k\) common edges \(k\) times. For ordered pairs of simple cycles of lengths at most 14 that share \(k\ge 2\) edges, subtract the excess by charging \((k-1)/k\) at each shared edge. Write \(D_l\) for this weighted correction per vertex with first length \(l\), including self-pairs. The mean conflicting activity in the length group, weighted by the single object activities, is at most \(l\theta_s-D_l/S_l\). Jensen's inequality for the absence bound at scale \(t\) and integration give the first term below.

Next hold the singles at full activity and scale the pairs by \(t\) from zero to one. A pair of length \(L\) has at most \(L(\theta_s+t\theta_p)\) conflicting activity, again by summing over its edges and including itself. Thus
\[
\frac{\log Z_{\rm mix}}N\ge
\sum_l S_l\int_0^1 e^{-t(l\theta_s-D_l/S_l)}\,dt
+\sum_L P_L e^{-L\theta_s}\int_0^1 e^{-tL\theta_p}\,dt.
\]
The same finite local counts apply to all sufficiently large cubic quotients. Taking the thermodynamic limit yields the claimed lower bound after multiplying the exponential of the right-hand side by \(3/2\).

## Exact enumeration and arithmetic

In primitive coordinates \(A_x\) is joined to \(B_{x+s}\) for \(s\in\{0,e_1,e_2,e_3\}\). The program counts trails through the fixed edge \(A_0B_0\). Fixing the first traversal in that direction determines one representative per circuit. The other three edges incident to \(A_0\) are symmetric, so the program reserves one as the last edge and multiplies the count by three. With both edges reserved, the interior route of length \(2k\) is counted by joining two edge-simple paths of length \(k\) from the reserved endpoints, one traced backwards. Equal middle vertices and disjoint edge masks give a valid join. The OR of the vertex masks and the root bit gives the distinct vertex count. Returning through the root before the designated last step is allowed if it uses unused edges. Each length-\(l\) circuit contributes to the anchored count at all \(l\) edges, so \(S_l=(2/l)\sum_v n_{l,v}3^{-v}\), where \(n_{l,v}\) is the count anchored at one edge. The census is implemented directly from this path decomposition.

An additional search lists rooted simple cycles, using the order of the two incident edges at the root to remove reversal. It computes \(D_l\) using the ordered pairs containing the fixed edge and a factor of 2 for the number of edges per vertex. For \(P_L\), the search counts unordered edge-disjoint pairs of rooted simple cycles of total length \(L\). Each common vertex gives one rooted occurrence of that pair. Multiplying this per-vertex count by \(2/3^L\) therefore gives exactly the summed activities \(2r/3^L\) per vertex.

For each nonnegative \(u\), the odd Taylor polynomial through degree seven is a lower bound for \(e^{-u}\) by the sign of the exponential Taylor remainder. Integrating the polynomial with argument \(tu\) gives the bound for the integral. Both are clipped at zero as necessary. The final positive exponential is bounded below by its degree-five Taylor polynomial. All arithmetic for the census, pressure and final comparison uses Python integers or `Fraction`. The stated lower endpoint is rounded down. The computation continues with the upper bound below.


## Finite transfer for the upper endpoint

We use the following coordinates, covering argument and transfer matrix from barton87. The description of this construction is adapted from their certificate. [Original proof and code](https://github.com/lefttosolve2/open-math-agents/pull/228267)

## Coordinates and the 19-cell section

The diamond lattice is formed from two translates of the FCC lattice. Put
\[
 g=(0,1,1)/2,\quad e_1=(1,-1,0)/2,\quad e_2=(0,1,-1)/2.
\]
The usual FCC primitive vectors are \(g,g+e_1,g+e_1+e_2\), so \(e_1,e_2,g\) are also a basis. In layer \(j\), put \(A_j(p)=p+jg\) and \(B_j(q)=q+jg+(1,-1,-1)/4\), with \(p,q\in\langle e_1,e_2\rangle\). The three same-layer bonds of \(B_j(q)\) go to \(A_j(q)\), \(A_j(q+e_1)\), and \(A_j(q+e_1+e_2)\). The fourth bond joins \(A_{j-1}(q)\) to \(B_j(q)\). These are the four tetrahedral nearest-neighbor displacements.

Use the transverse periods \(19e_1\) and \(8e_1+e_2\), and the axial period \(hg\). The quotient \(Q_h\) has \(38h\) vertices. The transverse coordinates reduce to \(0,\ldots,18\) by \(e_1\mapsto 1\), \(e_2\mapsto-8\) in \(\mathbb Z/19\mathbb Z\). The checker uses the resulting three neighbor offsets \(0,1,-7\). This section is the index-19 triangular sublattice. The two equal-length vectors \(5e_1+3e_2\) and \(3e_1-2e_2\) both lie in the period lattice, have determinant of absolute value 19, and have squared length \(19|e_1|^2\). They therefore generate the same lattice.

## Upper bounds from periodic quotients of arbitrary finite index

We use the 2-lift comparison described in the earlier 16-cell certificate (#225758). Here the Eulerian orientation convergence theorem allows an index-19 section.

For a loopless 4-regular graph \(G\), make a bipartite graph with a left node for every edge and two right nodes for every original vertex. Each edge-node is linked to both copies of each of its endpoints. A perfect matching selects the head of each oriented edge and labels the two incoming edges at each vertex, so its matching count is \(2^{|V(G)|} E(G)\). A 2-lift of \(G\) induces a 2-lift of this bipartite graph. A bipartite graph's 2-lift has at most the square of its perfect matching count. Indeed, a matching of the lift projects to a spanning multiset of degree two. A doubled edge has one matching lift. A cycle of distinct edges is even and admits two decompositions into ordered alternating matchings in the base. In the lift it admits either two matching preimages, when it splits into two cycles, or zero, when it lifts to a single cycle. In the latter case the two copies of each edge have the same parity around the lifted cycle, so neither alternating matching uses exactly one of each. This gives the inequality by summing over projected multisets, including graphs with parallel edges. Consequently a 2-lift \(H\) of \(G\) satisfies \(E(H)\le E(G)^2\).

For any fixed \(h\ge 2\), double each of the three period vectors of \(Q_h\) repeatedly, one at a time. Every comparison is a 2-lift and the period lattice after each group of three doublings is scaled by two. These finite Eulerian quotients converge locally to the diamond lattice as their shortest nonzero period goes to infinity. Interleave these quotients with the original growing periodic boxes. Theorem 1.3 of Bencs, Borbényi and Csikvári applies to this Benjamini–Schramm convergent sequence and gives a common limit of per-vertex log counts. Thus \(w\le E(Q_h)^{1/(38h)}\) for each fixed \(h\). The use of this theorem is what lets the 19-cell torus provide a bound for the original thermodynamic limit.

[Bencs, Borbényi and Csikvári, *Number of Eulerian orientations for Benjamini–Schramm convergent graph sequences*, Theorem 1.3](https://arxiv.org/abs/2409.18012)

## Transfer and exact arithmetic

Give a gap bond bit 1 when it points up and a same-layer bond bit 1 when it points toward its \(A\) vertex. Let \(M(d,u)\) count same-layer bit assignments for given lower and upper gap states \(d,u\). The local ice rule is that the sum of the three horizontal bits equals one plus the vertical bit. At \(B\), this follows because the downward gap contributes \(d\) to indegree and the three horizontal bonds contribute three minus their bit sum. At \(A\), the upward gap contributes \(1-u\) to indegree and the horizontal bonds contribute their bit sum. Closing the layers gives \(E(Q_h)=\operatorname{tr}(M^h)\).


The same-layer ice tensors have six allowed orientations. The program sums these exactly, slicing five internal bonds and pairing complemented assignments. It checks the maximum possible sum before each fixed-width integer addition. The initial witness has every entry equal to one billion. Seven transfer applications, each normalized to positive integers within each conserved flux sector, give a new test vector. Its accuracy need not be assumed. An eighth exact application gives the largest component ratio `R = max_i (Mᵀv)_i / v_i` over all 524,288 boundary states. Positivity implies the spectral bound directly by iteration. The final endpoint rounds the 38th root of R upwards on a rational grid by comparing integer powers. The one-cell transfer, complemented slicing on three cells and the 19-cell maximum row sum are all checked before accepting the result.

Run `python -I run.py` with Python 3.12 and NumPy. Both endpoints are computed from scratch.
