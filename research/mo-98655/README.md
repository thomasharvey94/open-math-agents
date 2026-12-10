# Exact G-test bounds for geometrically tailed counts

The source asks how to calibrate the multinomial likelihood-ratio statistic when observations fall in countably many cells $(i,j)$ with geometrically decaying probabilities. A finite, pooled calculation gives a certified interval for the full-count p-value. An analyst can reject when the interval's upper endpoint is at most the chosen significance level or retain the null at that level when its lower endpoint exceeds it. The calculation assumes independent observations from a fully specified joint categorical law. It allows dependence between the two coordinates of each individual observation. [MathOverflow 98655](https://mathoverflow.net/questions/98655)

Exact multinomial likelihood-ratio calculations on finite alphabets are established. The contribution here is a finite enclosure for the full statistic on the source's countable alphabet, including its error bound and a calculation that keeps ties exact. [Resin, *A Simple Algorithm for Exact Multinomial Tests*](https://doi.org/10.1080/10618600.2022.2102026)

## Pooling gives a two-sided certificate

Write $N=\sum_a n_a$ and let $p_a$ be the model probability of cell $a$. Define

$$
S(x)=\sum_{a:n_a>0}n_a\log(n_a/p_a),\qquad G(x)=2S(x)-2N\log N.
$$

The sum is finite for every sample. With $N$ fixed, $S$ and $G$ give the same tail ordering. A count in a cell with model probability zero has infinite likelihood-ratio score and therefore has zero probability of occurring under the null. Such cells can be removed from the null's alphabet.

Retain a finite set $F$ of cells and give the pooled exterior probability $\beta=\sum_{a\notin F}p_a$. Write $K=\sum_{a\notin F}n_a$ for the observed count in that exterior. The pooled score $S_F$ replaces the exterior sum with $K\log(K/\beta)$, taken to be zero if $K=0$. The log-sum inequality gives $S_F\le S$, and the scores agree if $K=0$. One direct proof for $K>0$ multiplies $\log t\le t-1$ by $n_a$ with $t=(K/\beta)/(n_a/p_a)$ for each used exterior cell. Summing gives

$$
 K\log(K/\beta)-\sum_{a\notin F:n_a>0}n_a\log(n_a/p_a)
 \le (K/\beta)\sum_{a\notin F:n_a>0}p_a-K\le0.
$$

Let $z=S(x_{\rm obs})$ be the **full** observed score, including any observed exterior labels. Define the exact p-value $p_*=\Pr_0(S\ge z)$, and set

$$
 L_F=\Pr_0(S_F\ge z),\qquad U_F=\Pr_0(S_F\ge z)+\Pr_0(S_F<z,\ K>0).
$$

The event used for $L_F$ is contained in the full tail event. Any full tail outcome left out of $L_F$ must have $K>0$, which proves $L_F\le p_*\le U_F$. Both endpoints use the finite multinomial law on $F$ and the single exterior cell. The width satisfies

$$
 U_F-L_F\le \Pr_0(K>0)=1-(1-\beta)^N\le N\beta.
$$

Refining the retained set increases the pooled score pointwise by the same log-sum inequality. The lower bound therefore increases. The upper bound is the probability of $\{S_F\ge z\}\cup\{K>0\}$ and decreases under refinement, since outcomes that already have no exterior count retain their full score. In particular, the interval shrinks to the exact p-value as the omitted mass tends to zero.

If $p_{ij}\le C r^i s^j$ for $i,j\ge0$ and $0\le r,s<1$, retaining $0\le i<M$ and $0\le j<J$ gives

$$
 \beta\le \frac{C\,(r^M+s^J-r^M s^J)}{(1-r)(1-s)}.
$$

For a product geometric model with $C=(1-r)(1-s)$ this is an equality. The geometric formula controls a finite-sample numerical error. It does not use a chi-squared approximation to the full test. Also, for fixed finite threshold $z$, any sample containing a cell of probability $p_a\le e^{-z}$ satisfies $S\ge z$ because its contribution alone is at least $\log(1/p_a)$. An exterior cutoff that certifies this for every omitted cell makes the p-value exactly a finite calculation, even if a coarser enclosure is cheaper.

The inclusive-tail p-value is superuniform under the simple null. For a level $\alpha$, the rejection set $\{x:p_*(x)\le\alpha\}$ is the union of the nested score tails starting at its members. There are countably many sample words, and every finite union of those tails has measure at most $\alpha$. The conservative decision $U_F\le\alpha$ consequently has type-I error at most $\alpha$. Fitting $p$ to the same observations changes the statistic's null calibration. The guarantee here is for a prespecified law, or a law that is actually known conditional on independent design information. It also relies on independence between observations to use the multinomial law and the formula for $\Pr(K>0)$.

## Exact finite calculation

For rational cell probabilities, compare scores using

$$
 \exp(S)=\prod_{a:n_a>0}(n_a/p_a)^{n_a}.
$$

The comparison, including equality, can be made with exact integers after putting the finite probabilities over a common denominator. No values of logarithms enter the computation. Enumerating all finite histograms is unnecessary for the examples. Condition on counts in the first categories of the enumeration and let $k$ observations remain. If the probabilities of the unassigned categories sum to $s$ and their smallest positive one is $p_{\min}$, the contribution of the remaining counts to this product lies between $(k/s)^k$ and $(k/p_{\min})^k$. The lower bound is log-sum. The upper bound uses that each of the remaining counts is at most $k$. These bounds classify some entire subtrees as above or below the threshold.

For a classified subtree, the unassigned mass sums by the multinomial theorem to $s^k$ times the fixed-prefix mass and its combinatorial coefficient. For a below-threshold subtree, the ambiguous contribution is computed as the difference of the subtree masses with and without allowing the exterior category. The exterior category is processed last. If a subtree containing at least one possible tail draw cannot be classified, the recursion assigns the next count and continues. The accompanying code independently checks the exact intervals against word-by-word enumeration for a three-cell null, including ties, empty samples and no discarded mass.

## Worked decision with published counts

The authors' `Mite/mite.txt` records counts of 35 oribatid mite morphospecies in 70 substrate cores. As a small reproducible example, use the first five cores and the columns `Phthirsp` and `Rhysardu`. The five observed pairs are $(5,3),(7,0),(3,1),(7,2),(8,9)$. The illustrative reference law is the product of two geometric distributions on $\{0,1,\ldots\}$ with ratio $1/2$, chosen as a fixed hypothetical null for this replay. [Borcard and Legendre data release](https://www.numericalecology.com/data/oribates.html)

| Retained cells | Exact outward-rounded p-value enclosure | Decision at 5% |
| --- | --- | --- |
| $6\times6$ | $[0,\ 0.1457091503]$ | Unresolved |
| $8\times8$ | $[0.0000000021,\ 0.0383829605]$ | Reject under the stated null |
| $10\times10$ | $[0.0000000314,\ 0.0097228511]$ | Reject under the stated null |

The result shows how much resolution is needed to cross the specified decision threshold for these observations. The historical soil cores were collected to study spatial structure. A field-wide ecological conclusion would require an appropriate sampling model and a scientific justification for the specified reference law. [Borcard, Legendre and Drapeau, *Partialling out the spatial component of ecological variation*](https://doi.org/10.2307/1940179)

For this particular equal-ratio null, a second computation gives the full p-value exactly. Let $L$ be the sum of all $2N$ count coordinates. Each ordered word with sum $L$ has probability $2^{-(L+2N)}$. Write $\pi$ for the partition of the draw indices into blocks of equal joint labels, with block sizes $b_B$. The score product is $2^{L+2N}\prod_B b_B^{b_B}$.

For a fixed partition $\pi$, the number of words with sum $L$ satisfying all its within-block equalities is the coefficient of $z^L$ in $\prod_B(1-z^{b_B})^{-2}$. A block of size $b$ can use any of the $s+1$ ordered nonnegative pairs with coordinate sum $s$, which contributes $(s+1)z^{bs}$. Subtracting the exact counts of all strictly coarser partitions enforces equality precisely on the given blocks. The implementation checks that the exact counts sum to $\binom{L+2N-1}{2N-1}$ at each finite level. Above the first $L$ for which $2^{L+2N}$ already reaches the score threshold, every word is in the tail. The mass of those levels is the probability that $2N$ successes have yet to occur after $L+2N-1$ fair Bernoulli trials. This is an exact finite binomial sum. The partition calculation is intended for small $N$.

For the five cores the observed score threshold is $2^{55}$. The independent check gives $p_*=234298963/562949953421312$, which lies in $[0.000000416198,0.000000416199]$ and verifies both pooled enclosures. The special calculation uses the equal $1/2$ ratios. The general pooled certificate applies to other fully specified joint laws.

Run `python benchmark/geometric_fit.py` for the first two rows and the exhaustive checks. Run `python benchmark/geometric_fit.py 10` for the narrower interval, which takes longer.

## Lean verification

The [formal statement](formal/statements/mo-98655.lean) defines both statistics on iid words directly from the joint cell law. The [proof](formal/proofs/mo-98655.lean) derives log-sum, proves the two score-tail inclusions and computes the omitted-word probability from the product law. The [finite-sum lemmas](formal/FinitePooled.lean) prove that both terms in the enclosure are finite sums of product masses over pooled words. The project checker accepted the proof with only the standard logical axioms, and the finite-sum lemmas passed the same axiom audit. Run `bash formal/check.sh /path/to/pinned-lake-project` with the pinned Lean toolchain on `PATH` to replay the files.
