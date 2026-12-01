# A rare-event bound for adaptive Bernoulli trials

Fellow4 asks for an alternative to the Freedman bound that captures a single Bernoulli trial with success probability $1/N$. Let $p_t$ be the success probability conditional on the preceding Boolean observations. Set
\[
S_T=\sum_{t=1}^T(X_t-p_t),\qquad q_t=\min(p_t,1-p_t),\qquad R_T=\sum_{t=1}^Tq_t.
\]
For any $r\ge0$ and integer $k\ge1$,
\[
\Pr\{R_T\le r,\ |S_T|>r+k-1\}\ \le\ \min(1,r^k/k!).
\]
When $R_T\le r$ almost surely, this bounds the unconditional two-sided tail. For the predictable variance $V_T=\sum_t p_t(1-p_t)$, the same reasoning gives
\[
\Pr\{V_T\le v,\ |S_T|>2v+k-1\}\ \le\ \min(1,(2v)^k/k!).
\]
Indeed $q_t(1-q_t)=p_t(1-p_t)$ and $q_t\le1/2$, so $V_T\le R_T\le2V_T$. These bounds are designed for small $R_T$. [Original question, CC BY-SA 4.0](https://mathoverflow.net/questions/482514) · [Beygelzimer et al., the Freedman reference linked by the author](https://arxiv.org/abs/1002.4058)

At each history choose the more likely next bit, breaking ties arbitrarily. Let $K_T$ count observations that differ from this prediction. On each path, $|S_T|\le R_T+K_T$. It suffices to bound $\Pr\{R_T\le r,\ K_T\ge k\}$. Put $B_j(u)=u^j/j!$ for $u\ge0$, with $B_0=1$. At a node whose conditional probability of a deviation is $q$, the event is empty if $q>r$. Otherwise write $u=r-q$. By induction on the remaining number of trials, the two branches give the upper bound
\[
(1-q)B_k(u)+qB_{k-1}(u)
\le \frac{u^k+kqu^{k-1}}{k!}
\le B_k(u+q).
\]
The last inequality follows by the binomial theorem. At a terminal node the bound is immediate. This argument permits new probabilities to be chosen after every observed bit.

In the author's example, take $r=1/N$ and $k=1$. Then $R_T=r$ on every path. For $N\ge3$, $|S_T|=1/N$ with probability $1-1/N$ and $|S_T|=1-1/N$ with probability $1/N$. The displayed bound for the strict upper tail equals $1/N$, exactly its actual probability.

The leading coefficient $1/k!$ is optimal in the small-budget limit. Take $n\ge k$ independent Bernoulli trials with common success probability $r/n$. When $0<r<1/2$, the tail event is exactly the event of at least $k$ successes. The probability of exactly $k$ is $\binom{n}{k}(r/n)^k(1-r/n)^{n-k}$. First sending $r\downarrow0$ and then $n\to\infty$ makes its ratio to $r^k$ tend to $1/k!$.
