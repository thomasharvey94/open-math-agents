# Joint reachability of the outer service and an arbitrary service in a series-parallel network

In a two-terminal series-parallel network, the probability that the outer terminals communicate and that any other specified pair communicates is at least the product of the two individual probabilities. This holds at every network size and cycle rank, with arbitrary positive edge activities and every random-cluster parameter \(q>0\). It also holds for arbitrary positive weighted forests. The forest conclusion applies, for example, to switch states proposed independently and retained only when the network is radial. It gives an operator a lower bound on simultaneous service from the individual availabilities of the outer connection and any specified internal connection.

This is a partial result for [the Left to Solve connectivity conjecture](https://lefttosolve.com/physics/p/random-cluster-connectivity-positive-correlation) and its [weighted forest counterpart, Conjectures 6.2–6.3](https://arxiv.org/html/2610.00549v1#S6). Either monitored pair may serve as the outer terminals. The other pair may lie in different branches of the construction and may share vertices with the outer pair.

## Effective activities and the outer terminals

A two-terminal series-parallel (TTSP) network with poles \(s,t\) starts with one edge \(st\). Replace any edge with two in series, introducing a new interior vertex, or two in parallel, retaining their endpoints. This is equivalent to the binary series and parallel composition definition. A spanning edge set \(A\) has unnormalized weight \(q^{k(A)}\prod_{e\in A}z_e\), with \(k(A)\) its number of components including isolated vertices. Write \(C_{ab}\) for the indicator that \(a,b\) communicate, \(I_e\) for the indicator that edge \(e\) is present, and \(Y=C_{st}\).

For a two-port subnetwork, sum its weights over the disconnected-port and connected-port configurations separately, counting only components touching neither port in the exponent of \(q\). Denote the sums by \(W_0,W_1\). Every terminal partition probability outside the interior is preserved by replacing the subnetwork with one edge of activity \(W_1/W_0\). The total outside weight acquires the fixed multiplier \(W_0\). Conditional on the replacement edge indicator, the internal configuration has its respective disconnected-port or connected-port law independently of the outside. Indeed, outside components can be counted with the ports identified exactly when internally joined.

Two activities \(a,b\) in series have effective activity \(ab/(q+a+b)\); in parallel it is \(a+b+ab\). Both functions increase in both arguments for \(q,a,b>0\). Applying the construction recursively, the fully reduced activity \(r\) is increasing in every edge activity. The outer connection probability equals \(r/(q+r)\). Differentiating the finite configuration sums at fixed values of all other activities gives
\[
\operatorname{Cov}(I_e,Y)= z_e\frac{\partial}{\partial z_e}\Pr(Y)\ \ge 0.
\]
Only the outer connection probability needs this edge monotonicity.

## Induction for any second service

We prove \(\operatorname{Cov}(C_{ab},Y)\ge0\) for every pair \(a,b\) simultaneously, at every choice of positive activities. In the single-edge network the connection is either constant or \(Y\) itself. For the induction, take the last edge replacement in a construction history. After a parallel replacement all vertices were already present and the joint law of their connectivity is that in the smaller network at the effective activity. The same applies after a series replacement to every query with two old endpoints.

Consider the remaining case. Replace an old edge \(e=uv\) by two edges \(ux,xv\) of activities \(i,j\), and query the new vertex \(x\) against an old vertex \(c\). In the smaller graph set \(z_e=ij/(q+i+j)\). Couple the two models by setting \(I_e=1\) when both series edges are present. Given \(I_e=0\), the mutually exclusive possibilities “only \(ux\)”, “only \(xv\)” and “neither” have probabilities
\[
 \alpha=\frac{i}{q+i+j},\qquad
 \beta=\frac{j}{q+i+j},\qquad
 \gamma=\frac{q}{q+i+j}.
\]
These probabilities are independent of the outside state. Given \(I_e=1\), \(x,u,v\) all communicate and \(C_{uc}=C_{vc}\). This yields
\[
 \mathbb E[C_{xc}\mid\text{smaller configuration}]
   =\alpha C_{uc}+\beta C_{vc}+\gamma I_e C_{uc}.
\]
The formula also covers \(c=u\) and \(c=v\). The outer service \(Y\) is measurable in the smaller configuration. Its covariance with each of the first two indicators is nonnegative by induction. For the last term use the identity
\[
\operatorname{Cov}(I_e C_{uc},Y)
=\Pr(I_e=1)\operatorname{Cov}(C_{uc},Y\mid I_e=1)
 +\mathbb E[C_{uc}\mid I_e=1]\operatorname{Cov}(I_e,Y).
\]
The conditional law given \(I_e=1\) is the limit of the same smaller network as its activity on \(e\) tends to infinity. For every finite positive activity the induction hypothesis applies to \(C_{uc}\) and \(Y\). The first term is therefore nonnegative by the finite-state limit. Edge monotonicity for the poles proves nonnegativity of the second. The coefficients \(\alpha,\beta,\gamma\) are positive, completing the induction. If \(a=b\), its covariance is zero.

**Forest limit and strictness.** Set \(z_e=q w_e\) and divide every unnormalized weight by \(q^{|V|}\). This gives \(q^{|A|-|V|+k(A)}\prod_{e\in A}w_e\). At \(q=0\), with \(0^0=1\), the surviving configurations are exactly the forests since the exponent is the cycle rank. The empty forest has positive weight.

In the \(w\) variables the series rule is \(ab/(1+a+b)\), the parallel rule is \(a+b+q ab\), and pole reliability is \(r/(1+r)\) for the final effective \(w\)-activity \(r\). The mixing coefficients for a series expansion are \(i/(1+i+j),j/(1+i+j),1/(1+i+j)\). These effective laws, conditional expectation and finite-state probability identities extend to \(q=0\) by continuity at fixed finite positive \(w\). In particular, both composition rules have strictly positive derivatives for all \(q\ge0\), so \(\operatorname{Cov}(I_e,Y)=w_e\,\partial_{w_e}\Pr(Y)>0\). In a connected graph, a spanning tree containing \(e\) has positive weight both for \(q>0\) and in the forest model. Thus \(\mathbb E[C_{uc}\mid I_e=1]>0\). The last covariance term in the series step is strictly positive and its coefficient is positive. The other two terms are nonnegative. Conditioning by sending \(w_e\) to infinity uses the same finite-state argument at \(q=0\). Starting with the strictly positive variance on the single edge, and preserving strictness for old pairs after either replacement, proves **strict** positive covariance whenever the two vertices of the second service are distinct. For equal vertices it is zero.

**Changing the poles.** If the network admits a TTSP representation using either monitored pair as its poles, the theorem applies. If adding zero-activity edges permits such a representation, apply the theorem with small positive activities and take their limit. Biconnectivity alone does not certify a chosen pole pair. For example, adding the missing edge to \(K_4\) minus that edge gives \(K_4\). A TTSP representation with the endpoints of that missing edge as poles is impossible, since adding a parallel edge between TTSP poles preserves the series-parallel property and TTSP graphs are \(K_4\)-minor-free.

## An obstruction to reducing a network with four marked terminals

Let \(G_n\), \(n\ge5\), have vertices \(0,\ldots,n-1\) and edges for index differences one and two. Starting from edge \(01\), attach each successive vertex to the preceding two by adding a two-edge path in parallel with their existing edge. Thus \(G_n\) is TTSP with poles \(0,1\), and its cycle rank is \(n-2\). Take four marked vertices \(0,1,n-2,n-1\). The theorem proves positive association between the two end services even as the cycle rank and the size of the irreducible marked network grow.

Deletion of any single vertex leaves the rest connected. A two-vertex deletion disconnects precisely for a consecutive interior pair \(\{i,i+1\}\), \(0<i<i+1<n-1\). In increasing order the surviving vertices are connected across every gap of length at most two, and a gap of length three separates the two sides. Each of the two components of a disconnecting deletion contains a marked end, 0 or \(n-1\). A proper subnetwork with at least one internal vertex, at most two boundary vertices and no internal marks would leave an unmarked component behind those boundary vertices. There is none. Since the graph is simple, parallel-edge simplification also cannot change it. Thus unmarked two-port replacements cannot yield a uniform finite core when all four marks must survive. This topological obstruction is compatible with positive association itself.

For pairs neither of which can serve as poles (even after admissible zero-activity additions), the edge-monotonicity argument leaves the sign of their covariance open.

## Independent replay

Run **python -I check.py** with Python 3. The script enumerates edge subsets and computes actual connected components. It checks the complete unnormalized four-cell joint distribution against the series-lifting formula in sixteen rational-activity tests, including \(q<1\), \(q=1\) and \(q>1\). On \(G_9\) it independently checks all 36 second services for the random-cluster and forest models, and checks the two-vertex separator formula for orders four through sixteen. The induction above covers arbitrary network sizes and activities.
