# Independent checks for nonzero Poisson scan targets

Let \(K\) count arrivals in \((0,T]\), and \(C(s)\) count arrivals in \((s,s+\tau]\) for \(0\le s\le T-\tau\), where \(0<\tau\le T\). Let \(x=\tau/T\) and \(H_n=\{\exists s,\ C(s)=n\}\). Conditional on \(K=k\), the sorted arrival times \(t_1,\ldots,t_k\) are uniform order statistics. Their \(k+1\) spacings, including the two endpoint spacings, have constant density \(k!/T^k\) on the simplex, in coordinates obtained by omitting any one spacing. With probability one the count changes one at a time, so its range contains every integer between its minimum and maximum. [Gallager, conditional arrival densities](https://eng.libretexts.org/Bookshelves/Electrical_Engineering/Signal_Processing_and_Modeling/Discrete_Stochastic_Processes_%28Gallager%29/02%3A_Poisson_Processes/2.05%3A_Conditional_Arrival_Densities_and_Order_Statistics) · [Devroye, uniform spacings](https://www.cs.fsu.edu/~mascagni/Devroye.pdf#page=227)

## \(K=n\) and \(K=n+1\)

When \(K=n\ge1\), an admissible window contains all the points exactly when their range is at most \(\tau\), up to null boundary configurations. The CDF of the range of \(n\) uniforms gives

\[
\Pr(H_n\mid K=n)=n x^{n-1}-(n-1)x^n.
\]

For \(n\ge2\), the density of the normalized range follows by fixing the sample minimum and maximum and integrating the other \(n-2\) points between them. For \(n=1\) the range is zero. [David and Nagaraja, order statistics](https://doi.org/10.1137/1.9780898719062) · [Explicit uniform range CDF](https://www.randomservices.org/random/sample/OrderStatistics.html)

Suppose \(n\ge2\), \(K=n+1\) and \(T\ge2\tau\). The minimum window count is at most \(n\) because two disjoint windows cannot each contain all \(n+1\) arrivals. Thus \(H_n\) occurs if either the first or the last group of \(n\) arrivals spans at most \(\tau\). Each normalized span is a sum of \(n-1\) spacings and has a \(\mathrm{Beta}(n-1,3)\) distribution. Its CDF at \(x\) is

\[
\binom{n+1}{2}x^{n-1}(1-x)^2+(n+1)x^n(1-x)+x^{n+1}.
\]

For the intersection, let \(a,b\) be the two outer gaps between the arrivals, and \(z\) the sum of the intermediate gaps, all normalized by \(T\). Both spans are at most \(x\) when \(a,b\le x-z\). For \(n\ge3\) the density in these three coordinates is \((n+1)!z^{n-3}(1-a-b-z)/(n-3)!\), since there are two endpoint gaps. Because \(x\le1/2\), the entire square \(0\le a,b\le x-z\) lies in the simplex for \(0\le z\le x\). Integration in \(a,b\) replaces \(1-a-b-z\) by \((1-x)(x-z)^2\). Integrating in \(z\) gives \(2(n+1)(1-x)x^n\). At \(n=2\) there are no intermediate gaps, and integrating \(6(1-a-b)\) over \([0,x]^2\) gives the same expression. Consequently,

\[
\Pr(H_n\mid K=n+1)=n(n+1)x^{n-1}(1-x)^2+2x^{n+1}.
\]

## Target one at even total near the packing threshold

For \(K=2m\), \(m\ge1\), and \(T\ge m\tau\), the exact probability is

\[
\Pr(H_1\mid K=2m)=1-\frac{\binom{2m}{m}}{m+1}
     \big((m+1)x-1\big)_+^{2m}.
\]

At least one window contains a point. Therefore \(H_1\) fails exactly when every window contains two or more points. Let \(g_0,\ldots,g_{2m}\) be the spacings. At \(s=0\), this requires \(g_0+g_1\le\tau\), and the terminal window requires \(g_{2m-1}+g_{2m}\le\tau\). After any arrival \(t_i\) leaves the window, the next two points must enter by \(t_i+\tau\) if \(t_i\) is a valid window start. When \(t_i>T-\tau\) their span from \(t_i\) is already less than \(\tau\). These conditions give exactly \(g_i+g_{i+1}\le\tau\) for every \(i\), outside the null boundaries.

Let \(a_1,\ldots,a_m\) denote the odd-indexed gaps, set \(a_0=a_{m+1}=0\), and put \(\delta=(m+1)\tau-T\). The even gaps have upper limits \(b_j=\tau-\max(a_j,a_{j+1})\), \(0\le j\le m\). Subtract the even gaps from these limits. The resulting nonnegative deficits sum to \(\delta-V(a)\), where

\[
V(a)=\sum_{j=0}^{m}\max(a_j,a_{j+1})-\sum_{j=1}^m a_j
     =\tfrac12\sum_{j=0}^{m}|a_{j+1}-a_j|.
\]

Since \(V(a)\ge\max_j a_j\) and \(\delta\le\tau\), every individual deficit is automatically at most its limit \(b_j\). For \(\delta>0\) the even-gap section has volume \((\delta-V(a))^m/m!\) when \(V(a)\le\delta\). When \(\delta\le0\), the feasible section has zero volume.

In a chamber given by one strict ordering of the \(m\) odd gaps, use increments \(z_\ell\) between their ordered values. At level \(\ell\) let \(S_\ell\) be the indices whose gaps include that increment. Then \(V=\sum_\ell c(S_\ell)z_\ell\), where \(c(S)\) counts contiguous runs in \(S\). Indeed, each run at a given height contributes one upward crossing of that height to \(V\). Changing variables to \(c(S_\ell)z_\ell\) gives chamber volume

\[
\frac{\delta^{2m}}{(2m)!}\prod_{\ell=1}^{m}\frac1{c(S_\ell)}.
\]

To sum over chambers, let \(F(S)\) be the sum of the same products over all orders of removal from \(S\). Then \(F(\varnothing)=1\) and \(c(S)F(S)=\sum_{i\in S}F(S\setminus\{i\})\). Induction shows \(F(S)=\prod_{R} \mathrm{Cat}_{|R|}\), with \(R\) ranging over its contiguous runs. Removing a vertex from a run of length \(d\) splits it into lengths \(j\) and \(d-1-j\). The sum over \(j\) is \(\mathrm{Cat}_d\) by the Catalan recurrence, so each run contributes one copy of the product. On the full path the result is \(\mathrm{Cat}_m\). Multiplying the summed volume by \((2m)!/T^{2m}\) gives the stated probability. [NIST DLMF, Catalan recurrence](https://dlmf.nist.gov/26.5.iii)

The formula covers arbitrarily many windows with \(T/\tau\) in \([m,m+1]\), including fractional final windows. For example, with \(m=8\) and \(T=8\tau\), the probability of **missing** level one conditional on 16 arrivals is \(1430/8^{16}\), about \(5.08\times10^{-12}\).

## Unconditional bounds for long horizons

Let \(Z\sim\mathrm{Poisson}(\lambda\tau)\), \(p_j=\Pr(Z=j)\), and \(b=\lfloor T/\tau\rfloor\). For positive \(n\),

\[
1-(1-p_n)^b
\ \le\Pr(H_n)\ \le\
\min\{1,\ \Pr(Z\ge n)+\lambda(T-\tau)p_{n-1},\
             \Pr(Z\le n)+\lambda(T-\tau)p_n\}.
\]

The \(b\) disjoint windows give the lower bound by independent increments. For the first upper bound, either the initial count is already at least \(n\) or an arrival enters and moves a count of \(n-1\) up to \(n\). The expected number of such entrances is \(\lambda(T-\tau)p_{n-1}\), by the Poisson arrival intensity and the count in the preceding window of length \(\tau\). The other bound uses the initial count being at most \(n\) or an arrival leaving and moving a count of \(n+1\) down to \(n\). Its expectation is \(\lambda(T-\tau)p_n\), calculated from the count in the following window of length \(\tau\). Both estimates use the probability of at least one crossing being at most the expected crossing count. These are inexpensive checks for a general solver at rare high and low targets. The disjoint-window lower bound also shows that for every fixed \(\lambda,\tau>0\) and \(n\ge0\), the unrestricted-horizon hit probability is one. [Alm, scan-statistic upcrossings](https://www2.math.uu.se/~sveralm/scan4abstr.html)

For the maximum scan, Naus summed determinants over strip occupancies for reciprocal integer fractions \(x\). Huntington and Naus used two simultaneous processes for arbitrary \(x\), consistent with a split at the end of the partial strip. These references cover the maximum-scan part of the exact-level calculation. [Wallenstein's historical review, pp. 8 and 12](https://ndl.ethernet.edu.et/bitstream/123456789/31198/1/Joseph%20Glaz.pdf#page=34) · [Huntington and Naus](https://doi.org/10.1214/aop/1176995725)

Huffer and Lin give an independent general algorithm for both extrema of consecutive uniform spacings. With at least \(n+1\) arrivals, the event that the minimum window count exceeds \(n\) is equivalent to the maximum sum of \(n+1\) consecutive spacings being at most \(\tau\), including the endpoint spacings. With at least \(n\ge2\) arrivals, the event that the maximum window count is below \(n\) is equivalent to the minimum sum of \(n-1\) consecutive **internal** spacings exceeding \(\tau\), up to null events. The two events are disjoint and exhaust misses of level \(n\). Their spacings algorithm can therefore also evaluate an exact-level hit probability. [Huffer and Lin](https://doi.org/10.1016/S0167-9473(97)00027-3)

Run the accompanying script with `python -B review/check_nonzero.py` from the package root. All 107 exact comparisons passed against the determinant implementation. The checks assess the cases and parameter ranges above.
