# A causal entropy certificate for finite signed Ising arrays

A readout designer can certify that a 32 × 32 frustrated source retains **at least 120.894359 bits of mutual information per array** through independent 10% bit flips. Four bits of causal memory and radius-one local sums suffice. This exceeds a proposed 100-bit information target for that specified model. The input entropy is at least **279.163703 bits**. Computation uses integer weights and outward rational bounds. A separate row-transfer calculation gives two-sided information estimates for thin arrays. [Thin-strip calculation](strip.md)

The MathOverflow question asks for a causal distribution with readily computable entropy below that of an Ising input to a discrete memoryless channel. The project statement by AndrewG179 already gives the parameter-only lower bound $L_0=\max(0,N-\sum_e|\beta J_e|/\ln 2)$. Bigdegenenergy and Interne52105110 submitted proofs of that statement. This supplement supplies a causal sampling rule, uses the locations and signs of the bonds, and treats the channel directly. [Original question](https://mathoverflow.net/questions/406613) · [Project statement](https://github.com/lefttosolve2/open-math-agents/pull/168309) · [Earlier proof](https://github.com/lefttosolve2/open-math-agents/pull/250233) · [Further proof](https://github.com/lefttosolve2/open-math-agents/pull/250280)

## Bound the next spin with local partition sums

On a finite free-boundary rectangle let $P(x)$ be proportional to $\prod_{uv}\exp(\beta J_{uv}x_ux_v)$ for spins $x_i\in\{-1,+1\}$. Couplings may have either sign and vary edge by edge. Fix an order on the $N$ vertices. The first spin $A=X_0$ is fair and independent of the relative spins $T_i=A X_i$ by global sign symmetry. In this orientation $T_0=+1$.

For site $i>0$, choose a small set $C_i$ of unexposed vertices including $i$. The implementation uses a ball of radius $d$ in the graph induced by the unexposed vertices. Write $B_i$ for the external vertex boundary of $C_i$. For a boundary assignment $b$, sum the product of all edge factors incident to $C_i$ over its spins, obtaining $Z_b$. Restricting to $T_i=+1$ gives $Z_b^+$. Record a few previously exposed spins in a state $s$. Minimize and maximize $Z_b^+/Z_b$ over all boundary assignments consistent with those recorded spins and with $T_0=+1$, wherever these constraints meet the boundary. Call the resulting interval $[l_i(s),u_i(s)]$.

For every full past with state $s$, its true positive-spin probability belongs to that interval. Indeed, group all outside completions consistent with that past according to their boundary assignments. The sum $a_b$ of their outside-edge products is nonnegative, and factorization of each full Gibbs weight gives

$$
   P(T_i=+1\mid T_{<i})=
   \frac{\sum_b a_b Z_b^+}{\sum_b a_b Z_b}.
$$

This is a weighted mean of the retained local ratios. Unrecorded boundary spins may be on either side of the exposure order. No independence assumption about these boundary spins is needed.

## The lower-entropy causal distribution

Use binary entropy $h_2(p)$ in bits. Write $s_-,s_+$ for the next states after observing either relative sign. Initialize $V_N=0$. At each step set

$$
 V_i(s)=\min_{q\in\{l_i(s),u_i(s)\}}\left[h_2(q)+(1-q)V_{i+1}(s_-)+qV_{i+1}(s_+)\right].
$$

The bracket is concave in $q$, so its minimum over the whole interval is reached at an endpoint. Backward induction bounds the conditional expected remaining entropy for every full history with that state. The entropy chain rule therefore gives $H(P)\ge1+V_1(s_0)$, with $s_0$ the state after the fixed positive anchor. Choosing a minimizing endpoint at each state constructs a causal law $Q$ with $H(Q)=1+V_1(s_0)$. To sample, draw one fair global sign, generate each relative spin at its stored rational endpoint and multiply all relative spins by the global sign. Equality of $P$ and $Q$ is unnecessary.

This value is the sharp lower bound over all causal laws obeying these intervals. Unmodeled compatibility among remote spins can increase the actual Ising entropy. Full memory and the entire remaining grid as the patch recover the exact Ising conditionals, at exponential cost. The cheaper comparison in the table sums the worst one-step reward at each site independently of the state transitions. On any instance the maximum with $L_0$ is also valid.

## Mutual information through a discrete memoryless channel

For a fixed binary-input channel with finite output and probability rows $W_-,W_+$, put

$$
 r(p)=H((1-p)W_-+pW_+)-(1-p)H(W_-)-pH(W_+).
$$

Entropy concavity makes $r$ concave. For independent uses of $W$, conditioning on the true input past yields

$$
 \begin{aligned}
 H(Y_i\mid Y_{<i})&\ge H(Y_i\mid Y_{<i},X_{<i})=H(Y_i\mid X_{<i}),\\
 I(X^N;Y^N)&\ge\sum_i \mathbf E\!\left[r\big(P(X_i=+1\mid X_{<i})\big)\right].
 \end{aligned}
$$

The equality uses the product channel and absence of feedback. The first reward is $r(1/2)$. For later spins the physical conditional equals $p$ or $1-p$ according to the fair, independent anchor. Replacing $h_2$ in the recursion by $\bar r(p)=(r(p)+r(1-p))/2$ therefore lower-bounds block mutual information by $r(1/2)+V_1(s_0)$. This recursion minimizes a sum of causal rewards. The output samples can contain information about earlier noisy spins, so actual block mutual information may exceed the bound. Divide by $N$ to obtain mutual information per site on the specified finite rectangle. An asymptotic rate additionally requires a specified growing array sequence and a limiting argument.

For the binary symmetric channel with crossover probability $e$, the algorithm uses $r(p)=h_2(e+(1-2e)p)-h_2(e)$. The displayed readout examples set $e=1/10$.

## Numerical replay

Every horizontal edge favors agreement. In the homogeneous case all vertical edges do too. In the frustrated case alternate columns of vertical edges favor disagreement, so every elementary square is frustrated. Every preferred pair has weight $k$ and its alternative weight 1, corresponding to $|\beta J|=\ln(k)/2$. With radius one and the last row-width many spins retained, the following are certified lower values in **bits per array**, rounded down.

| Grid | Bonds | $k$ | Prior $L_0$ | Sitewise entropy | Causal entropy | Channel information |
|---|---|---:|---:|---:|---:|---:|
| 3 × 3 | Homogeneous | 2 | 3 | 6.518457 | 7.056695 | 3.574596 |
| 3 × 3 | Homogeneous | 4 | 0 | 2.882294 | 3.143539 | 1.422509 |
| 3 × 3 | Frustrated | 2 | 3 | 6.834299 | 7.782511 | 4.017208 |
| 3 × 3 | Frustrated | 4 | 0 | 3.168114 | 5.465976 | 2.683286 |
| 5 × 6 | Homogeneous | 2 | 5.5 | 17.270411 | 19.808982 | 9.720903 |
| 5 × 6 | Homogeneous | 4 | 0 | 4.735279 | 5.274844 | 2.163866 |
| 5 × 6 | Frustrated | 2 | 5.5 | 19.030662 | 23.962663 | 12.187091 |
| 5 × 6 | Frustrated | 4 | 0 | 5.697181 | 13.148080 | 6.122161 |

On the four 3 × 3 cases, enumerating all 512 input configurations gives true entropies **7.796302, 4.109769, 8.185852, 6.826705** bits in table order, rounded down. Exact integer binary channel convolutions followed by entropy evaluation give true block mutual informations **4.249465, 2.428038, 4.457402, 3.937538** on the same convention. The enclosing intervals have width below $10^{-14}$ bit. The replay also tests the local intervals against all 255 proper nonempty anchored prefixes in each case. For a 2 × 2 grid the full patch and full memory reproduce the enumerated entropy within $10^{-10}$ bit.

For the 32 × 32 example use $k=4$, the frustrated pattern, radius one and four bits of memory. Standard row order certifies 82.863221 bits of entropy and 26.392457 bits of information. Sweeping four-column stripes top to bottom, left to right, allows the same memory to retain more neighboring spins. It certifies the 279.163703 and 120.894359 bounds above. Bonds crossing stripe boundaries remain in the Ising law and in the patch sums.

Run `python causal.py` with Python 3 and its standard library. `causal_bounds(...,policy={})` can fill a supplied dictionary with exact rational endpoint choices for `sample_policy`. A choice is accepted when outward intervals separate its value from the competing value or the two reward expressions agree by sign symmetry and matching child values. Requesting a policy raises an error on unresolved ties at the chosen precision. Lower-bound evaluation alone still works in that case. The replay certifies policies for both rewards in all eight table rows and both 32 × 32 sweeps.

Boundaries and local partition sums use exact integers and fractions. Binary logarithms use range reduction to $[1,2]$ and the first 20 terms of $2\,\operatorname{atanh}((x-1)/(x+1))$. A geometric tail encloses the remainder. All Bellman values round outward on a $2^{-44}$-bit grid. For fixed patch radius, maximum degree, and memory length $L$, the arithmetic-operation count grows linearly with the number of sites. Per site it includes enumeration of $2^{|C_i|+|B_i|}$ local assignments and evaluation of $2^L$ states. The number of bits needed for an exact partition sum depends on the input edge weights.

## Verification and related methods

[CausalPatch.lean](CausalPatch.lean) proves the boundary-mixture inequality, the compressed-state lower-bound recursion for arbitrary concave rewards, endpoint-policy attainment, the Shannon chain rule for finite positive weighted binary trees and concavity of the binary symmetric channel reward. The graph factorization and the discrete memoryless channel chain inequality are proved above. The Python implementation supplies the finite numerical certificates. Run `MATHLIB_PROJECT=/path/to/project bash replay.sh` against the pinned project to replay the Lean theorems and their axiom audits. [Numerical replay](causal.py) · [Thin-strip replay](strip.py)

The local conditional-entropy strategy is related to Chen and Siegel's bounds for stationary two-dimensional finite-state ISI channels. Backward propagation of interval conditional probabilities uses standard ideas for imprecise Markov chains. The signed finite-grid patch construction, endpoint sampler and the particular readout calculations above provide a concrete answer to the source question. [Chen and Siegel, DOI 10.1109/TIT.2005.860467](https://cmrr-star.ucsd.edu/static/pubs/sir_2d.pdf) · [de Cooman, Hermans and Quaeghebeur, *Imprecise Markov chains and their limit behaviour*](https://arxiv.org/abs/0801.0980)
