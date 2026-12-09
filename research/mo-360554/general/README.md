# Exact-count Poisson scans for general horizon ratios

The evaluator computes a certified interval for the probability that a homogeneous Poisson process has exactly \(n\) arrivals in some window \((t,t+\tau]\) with \(0\le t\le T-\tau\). A detector using a fixed-duration rolling count can use it to calculate the chance of seeing a given count anywhere in its monitoring period under a Poisson baseline. This is the probability asked for in [MathOverflow question 360554](https://mathoverflow.net/questions/360554/poisson-counting-process-subinterval-distribution).

```sh
python poisson_scan.py 5/2 1 6/5 2
python poisson_scan.py 21/4 1 32/21 4 --tolerance 1e-12
python -m unittest -v
```

The four arguments are \(T,\tau,\lambda,n\). Rational and finite decimal inputs are exact. The Python function `scan_probability_bounds` returns `Fraction` endpoints whose difference is at most `tolerance`. The command line rounds the decimal endpoints outward and `--fractions` prints the endpoints exactly. `conditional_hit_probability(T, tau, n, m)` returns the exact rational probability given \(N(T)=m\).

## Ordered phase coordinates

Write \(T=q\tau+r\) with \(0\le r<\tau\). Assume \(0<\tau<T\). Separate the arrivals into \(q\) full strips of length \(\tau\) and a partial strip of length \(r\) when \(r>0\). Each strip uses phase \(u\) measured from its left endpoint. Write \(c_j\) for the total arrivals in strip \(j\), indexed from zero, and \(y_j(u)\) for arrivals through phase \(u\). The window starting at \(j\tau+u\) sees

\[
C_j(u)=c_j-y_j(u)+y_{j+1}(u).
\]

In phases \(0\le u\le r\) when \(r>0\), this expression is scanned for \(0\le j<q\). In phases \(r<u\le\tau\) it is scanned for \(0\le j<q-1\). If \(r=0\) only the full strips and their \(q-1\) neighboring pairs are used. The endpoint \(t=(q-1)\tau\) in that case is the endpoint of the last scan pair at phase \(\tau\).

With probability one, the count as a function of chronological window start changes only by unit jumps. There are finitely many arrivals, and two arrival times almost surely never differ by exactly \(\tau\). Thus a scan misses \(n\) precisely when all window counts are below \(n\) or all are above \(n\), up to a null set. For either case the counts of each full strip are already on the required side, as each full strip is itself a window.

Set \(a_0=0\), \(a_{j+1}=a_j+c_j-n\), \(b_j=a_j+c_j\), and \(x_j(u)=a_j+y_j(u)\). Then \(C_j(u)-n=x_{j+1}(u)-x_j(u)\). In the below case the active coordinates must be strictly decreasing in \(j\). In the above case they must be strictly increasing. Each arrival increments a single coordinate by one.

## Determinant for a phase interval

Define \(K_w(k)=w^k/k!\) for integers \(k\ge0\) and zero for \(k<0\). For strictly ordered integer starts \(a_j\) and ends \(b_j\) in the same order, the phase volume of all unit-step words that preserve strict order over duration \(w\) is

\[
\det\big[K_w(b_i-a_j)\big]_{i,j}.
\]

For each permutation of the starts, the product of its matrix entries is the unrestricted phase volume for the rearranged starts. In fact, if a walk uses \(k_j\) increments of each coordinate and \(L=\sum_j k_j\), each word has volume \(w^L/L!\), and the number of words is \(L!/\prod_j k_j!\). In the determinant expansion, pair intersecting words by exchanging the two walks' histories up to the first collision. Before this collision all coordinates are distinct and only one moves at each step, so the collision determines the pair uniquely. The swap preserves chronological phase times and endpoints and changes the sign of the starting permutation. Every surviving word preserves order, so its starting permutation is the identity. This proves the determinant formula.

For \(r=0\) evaluate it directly with \(w=\tau\). For \(r>0\) all \(q+1\) coordinates are active on \([0,r]\), and the final coordinate has reached \(b_q\) by phase \(r\). Only the first \(q\) coordinates move on \([r,\tau]\). At the join they share the same order and have values in \(I=\{z\in\mathbb Z:z>b_q\}\) in the below case or \(I=\{z\in\mathbb Z:z<b_q\}\) in the above case. Define a \((q+1)\)-square matrix by

\[
D_{ij}=\sum_{z\in I}K_{\tau-r}(b_i-z)K_r(z-a_j)\quad(0\le i<q),
\qquad D_{qj}=K_r(b_q-a_j).
\]

Its determinant sums the products of the two phase volumes over all admissible ordered intermediate coordinate vectors. To see this, factor the matrix through the possible intermediate integers and a final distinguished index for \(b_q\). In the first factor the full rows send each integer \(z\) to \(b_i\) with weight \(K_{\tau-r}(b_i-z)\). The last row selects only the distinguished index with weight one. The second factor sends \(a_j\) to each intermediate value with weight \(K_r\). The kernel supports make the set of relevant intermediates finite. Cauchy–Binet expands the determinant into a sum over intermediate subsets containing the distinguished index. Sorting the full intermediates in the required order makes the two minors precisely the two ordered phase determinants. This gives the claimed volume at every rational or irrational ratio.

## Poisson weights and certification

Let \(V_m\) be the total miss volume at arrival count \(m\), obtained by summing the appropriate determinants over strip totals that sum to \(m\) and over the two sides of \(n\). The ordered-arrival density of a rate-\(\lambda\) Poisson process, including the probability of exactly \(m\) arrivals, is \(e^{-\lambda T}\lambda^m\). The unconditional hit probability is therefore

\[
e^{-\lambda T}\sum_{m=0}^\infty \lambda^m\left(\frac{T^m}{m!}-V_m\right).
\]

Conditioning on \(m\) gives \(1-m!V_m/T^m\). When \(n=0\), the evaluator uses the spacing formula directly. For \(m>0\), the \(m+1\) spacings, including the two endpoint spacings, are uniform on their sum simplex. Prescribing \(j\) spacings of at least \(\tau\) scales its volume by \(((T-j\tau)_+/T)^m\), so inclusion–exclusion gives the conditional hit probability. When \(m=0\), every available window is empty. If \(\tau>T\), the event is impossible. If \(\tau=T\), the probability is the single Poisson mass at \(n\).

The implementation first scales time by \(\lambda\) for the unconditional case, then takes common integer units for the rational lengths. It multiplies the kernel entries by \(M!\) at truncation cutoff \(M\), uses integer determinants, and divides by the resulting common scales. Every surviving term of a determinant at total count \(m\le M\) has nonnegative kernel displacements that sum to \(m\), so entries with displacement greater than \(M\) may be set to zero. No floating point arithmetic enters the result.

Write \(\mu=\lambda T\), \(S=\sum_{m=0}^M \mu^m/m!\), and let \(H\) denote the partial hit numerator of the displayed series. For \(M+2>\mu\), the residual exponential series is at most

\[
B=\frac{\mu^{M+1}/(M+1)!}{1-\mu/(M+2)}.
\]

Indeed, the first omitted term is \(\mu^{M+1}/(M+1)!\) and each subsequent term has ratio at most \(\mu/(M+2)\). If \(R\le B\) is the residual normalizing mass and \(0\le R_H\le R\) is its hit part, then

\[
\frac{H}{S+B}\;\le\;\frac{H+R_H}{S+R}\;\le\;\frac{H+B}{S+B}.
\]

This follows from \(0\le H\le S\) and monotonicity of \((H+R)/(S+R)\) in \(R\). Choosing \(M\) until \(B/(S+B)\) meets the requested tolerance proves the error guarantee. The single-window code also uses the known absence of hit mass outside its one arrival count to tighten the interval where that count is retained.

For \(d=q+\mathbf 1_{r>0}\), the method uses at most \(\binom{M+d}{d}\) possible strip totals per side and \(O(d^3)\) integer arithmetic operations per determinant after kernel tabulation. Total and side bounds prune the actual enumeration. The combinatorial cost can grow for many strips or large expected arrival counts. The tests cross-check the determinant with exhaustive phase-word enumeration at small arrival counts and with exact formulas for several boundary cases.
