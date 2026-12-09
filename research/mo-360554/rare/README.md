# Certified long-horizon Poisson scans for rare counts

A monitoring team can use this calculation to estimate how often a fixed-duration rolling count reaches an exact warning level under a homogeneous Poisson baseline. The calculation uses the [general determinant solver](../general/README.md) only over short horizons. It then encloses the probability over many scan windows using consecutive-hit probabilities and explicit remainder bounds.

Run from the `dec09-scan` directory.

```sh
python -m rare.rare_scan 33/4 1/2 8 15 --rank 3
python -m rare.rare_scan 240 1/2 8 15 --rank 3
python -m unittest discover -s rare -v
```

The first example scans 8.25 hours at a background intensity of 8 arrivals per hour. It tests for exactly 15 arrivals within a half hour, with 15 full start slabs and a final quarter-hour start slab. The certified probability interval is \([0.00258571403327,\ 0.00258618522223]\). The second example scans 240 hours and gives \([0.07620439584462,\ 0.07622253874683]\).

The Python function `rare_scan_bounds(T, tau, rate, count, rank)` returns exact rational enclosure endpoints. The local solver tolerance, `local_tolerance`, bounds the error of each short-horizon calculation. The final width also includes the omitted runs and outward interval rounding. Increasing `rank` requires solving longer local horizons and can sharpen the enclosure. For common block hits, the omitted-run bound can be wide.

## 1-dependent block events

Write \(T-\tau=m\tau+\rho\) with \(0\le\rho<\tau\). For \(1\le i\le m\), let \(E_i\) be the event of an exact-count hit with start in \([(i-1)\tau,i\tau]\). It depends on arrivals in \(((i-1)\tau,(i+1)\tau]\). Families of blocks whose indices are separated by at least two are independent, because their arrival intervals are disjoint. Each full event has the same probability \(p=\Pr(E_i)\). If \(\rho>0\), the last event restricts starts to \([m\tau,m\tau+\rho]\).

Let \(q_m\) be the probability of no hits in \(m\) full blocks, with \(q_0=q_{-1}=1\), and let \(r_j\) be the probability of \(j\) consecutive full hits. Inclusion–exclusion gives

\[
q_m=q_{m-1}+\sum_{j=1}^m(-1)^j r_jq_{m-j-1}.
\]

Terms whose selected subset omits the last block sum to \(q_{m-1}\). For a subset that selects the last block, take its maximal consecutive selected run ending at the last block. A run of length \(j\) contributes sign \((-1)^j\) and probability \(r_j\). The preceding block is unselected, so all earlier selected blocks are independent of the run. Their inclusion–exclusion sum is \(q_{m-j-1}\). This is the standard 1-dependent recurrence reported in Haiman (1999), equation (2.13), with credit there to his 1981 work. [George Haiman, *First passage time for some stationary processes*](https://www.academia.edu/111508689/First_passage_time_for_some_stationary_processes)

The local determinant solves for \(q_j\) on horizon \((j+1)\tau\) for \(j\le L\), where \(L\) is the retained rank. In the equation for \(q_j\), the last term is \((-1)^j r_j\). Inverting the equation encloses \(r_j\) from the earlier runs. The bounds intersect with \([0,p^{\lceil j/2\rceil}]\), since taking every other block in a run gives \(\lceil j/2\rceil\) independent hits.

## Fractional terminal block

For \(\rho>0\), let \(q_k^*\) be the no-hit probability for \(k-1\) full blocks followed by the partial block. Its local solve uses horizon \(k\tau+\rho\). Let \(r_j^*\) be the probability of a consecutive run of \(j\) hits ending with that partial block. The same terminal-run argument yields

\[
q_k^*=q_{k-1}+\sum_{j=1}^k(-1)^j r_j^*q_{k-j-1}.
\]

All multipliers on the right describe full blocks. The \(k\)-th coefficient is again determined by the first \(k\) local no-hit probabilities and the lower-order coefficients. The partial hit probability is at most \(p\), so every-other selection again gives \(0\le r_j^*\le p^{\lceil j/2\rceil}\). The final answer uses \(1-q_{m+1}^*\). With \(\rho=0\), it uses \(1-q_m\).

## Finite tail and rounding

For a recurrence at index \(k\), write \(A_k\) for the value through run order \(L\), and \(\bar p\) for the upper endpoint for \(p\). All multipliers are probabilities in \([0,1]\). The omitted terms are enclosed by

\[
-\sum_{\substack{L<j\le k\\ j\text{ odd}}}\bar p^{\lceil j/2\rceil}
\;\le\; q_k-A_k
\;\le\;\sum_{\substack{L<j\le k\\ j\text{ even}}}\bar p^{\lceil j/2\rceil}.
\]

The same inequality holds for the fractional recurrence with its corresponding \(A_k\). Each sum is a finite geometric sum. The code accumulates alternating terms as the index advances, so it also covers \(\bar p=1\) without a singular division. It clips the no-hit upper endpoint using both the previous no-hit upper endpoint and the probability of avoiding the independent alternating full blocks.

Calibration endpoints are rounded outward onto the integer grid of spacing \(10^{-d}\). Addition and subtraction are exact on that grid, and every multiplication rounds the lower endpoint down and the upper endpoint up. Induction on the recurrence proves every output enclosure. The propagation uses \(O(mL)\) fixed-point operations and retains only the most recent \(L+2\) full no-hit intervals. Each determinant calibration uses at most \((L+1)\tau\) of data. For short horizons, including a single window at \(T=\tau\), the code delegates directly to the determinant solver.
