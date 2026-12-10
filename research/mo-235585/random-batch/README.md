# When larger inspection batches cost more

Suppose a quality team buys a complete batch of checks each time, and stops once it has seen every required station. At four stations, changing a half-chance of a one-station visit into a two-station visit, while keeping a half-chance of checking all four, **raises the expected number of checks from 69/14 to 59/11**. Each individual visit is at least as large under the new policy. The new policy does use fewer visits. It saves money when the fixed overhead of a visit exceeds **1005/424 times the cost of one check**, about 2.37. This is a planning example under independent visits with uniformly selected stations conditional on size.

N. Gast asked whether the fixed-size coupon-quota result continues to hold for random batch sizes or nonuniform coupons. The project statement by @Nekonomist and its checked proof by @ECqwq establish the uniform fixed-size comparison. Their proof uses coverage of deficient sets per purchased coupon. The extensions below use the same quantity to compare arbitrary iid batch policies, with either random visit sizes or unequal station probabilities. Costs include the whole final visit. [Original question](https://mathoverflow.net/q/235585) · [Earlier Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/177107) · [Literature on nonuniform coupons and random quotas](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v20i2p33)

## A sufficient comparison for general policies

Let \(A\) and \(B\) be laws of iid visits. On each visit the pair consisting of a subset of stations and its nonnegative cost is drawn fresh. The cost may depend on that subset. Let \(c_L\) be the finite positive expected visit cost under policy \(L\). For every nonempty set \(D\) of required types define

\[
 r_L(D)=\Pr_L(D\subseteq S)/c_L.
\]

If \(r_B(D)\ge r_A(D)\) for every such set, policy B has no higher expected total cost for **any integer quotas on those types**. The budgets and stopping rules may be compared on different probability spaces. Assume each required station has positive inclusion probability under A. Its time to quota has finite mean, so the maximum over a finite number of stations also has finite mean. Singleton rate domination gives the corresponding property under B.

**Proof.** For a residual quota vector \(x\), let \(V_A(x)\) be expected cost from now until completion and \(N_t\) the vector of counts after \(t\) visits of A. The event that visit \(t+1\) is needed is determined before that visit. Independence and summation of nonnegative terms give

\[
 V_A(x)=c_A\sum_{t\ge0}\Pr(N_t\not\ge x).
\]

For a fixed new visit \(S\), subtract the value for the reduced quota \((x-1_S)^+\) from the value for \(x\), coupling the two futures with the same \(N_t\). At time \(t\) the difference of failure indicators is one precisely when the residual after \(N_t\) consists of some nonempty set \(D\) of unit deficits, all belonging to \(S\). All other cases give zero. Thus there exist nonnegative coefficients \(a_x(D)\), independent of \(S\), such that

\[
 V_A(x)-V_A((x-1_S)^+)=\sum_{D\ne\varnothing}a_x(D)\,1_{D\subseteq S}.
\]

Here \(a_x(D)\) is \(c_A\) times the sum over \(t\) of the probabilities of precisely that residual. These sums are finite by the finite expected completion time. For \(x\ne0\), the one-step recursion for A says that its expected drop in value is \(c_A\). Apply the rate comparison to each nonnegative coefficient: under B the expected drop is at least \(c_B\). For a run of B stopped at completion or at visit \(h\), sum the conditional drop inequalities on active visits. The terminal potential is nonnegative, so expected cost through that stop is at most \(V_A(x)\). Let \(h\) increase and use monotone convergence. This proves the comparison.

For equal per-check costs and whole batches, \(c_L=E|S|\). If one policy dominates for every possible quota, apply it to a single required hit on type \(i\). The geometric waiting cost is \(1/r_L(\{i\})\), so each singleton rate for B must be at least that for A. Since these rates sum to one across the entire station list, **all singleton rates must agree** for dominance over all quotas on that list. Unequal rates identify a quota disproving universal dominance.

## Random size, uniform subset given size

For a set of \(d\) stations,

\[
 r_L(D)=\frac{E {K\choose d}}{{n\choose d} E K}.
\]

Comparing these normalized binomial moments for \(1\le d\le n\) gives a finite sufficient test for all quotas. For constant \(K=k\), \({k\choose d}/k={k-1\choose d-1}/d\) is nondecreasing in \(k\), recovering the known fixed-size comparison. At equal mean size, a greater size in convex order suffices: \(k\mapsto {k\choose d}\) is discretely convex for \(d\ge2\), since its second forward difference is \({k\choose d-2}\). This statement concerns convex order, which requires more than comparing variances.

First-order stochastic growth of the visit size alone gives a different answer. Couple policies A and B by the same fair coin. On heads both visit all four stations. On tails A visits one uniform station and B visits a uniform pair (the pair can contain A's station). Both have quota one at every station. For a nonempty set of stations \(D\), put \(h_L(D)=\Pr_L(S\cap D\ne\varnothing)\). Inclusion-exclusion of the events that a station is still unseen, summed over time, gives

\[
 E_L[\text{visits}]=\sum_{D\ne\varnothing}(-1)^{|D|+1}/h_L(D).
\]

For \(d=|D|\), \(h_A=1/2+d/8\) and \(h_B=1-\binom{4-d}2/12\). Summation gives \(69/35\) visits under A and \(59/33\) under B. Multiplication by mean batch sizes \(5/2\) and \(3\) gives the costs stated above. With overhead \(h\) per visit and unit check cost the policies tie at \(h=1005/424\).

## Unequal probabilities with fixed batch sizes

Draw one station with probabilities 0.9 and 0.1, or draw both without replacement. With respective quotas 20 and 1, buying pairs costs 40 checks deterministically. For singletons the expected time to finish is at most the sum of the individual expected times, \(20/0.9+1/0.1=290/9<40\). Both stations have positive quotas. The exact finite-state calculation gives about 23.438 checks under singleton visits. Enlarging visits under weighted sampling without replacement can therefore increase cost even for fixed sizes.

## Replay

The [Lean comparison](QuotaComparison.lean) proves the infinite-horizon ordering for arbitrary probability masses on the subsets of a finite station list, arbitrary nonnegative subset-dependent charges, and arbitrary integer quotas. Its theorem `InspectionQuota.compare_word_exhaustions` sums the charges paid on every finite sequence of visits, weighting that sequence by the product of its batch probabilities. Taking the supremum over sequence lengths includes the full cost through completion and also covers infinite expectations. The proof requires positive mean cost for policy A and the stated coverage inequalities; it does not need to assume or separately establish finite completion time. Within-subset random charges of finite mean give the same expected-cost recursion by replacing each charge with its conditional mean. The Lean model takes those means as the charges. Run `bash check_quota.sh /path/to/pinned/mathlib/project` with the project's Lean toolchain to audit the theorem.

Run `python quota.py` with Python 3.10 or later. It uses rational arithmetic to compute expected costs from the finite residual-quota recursion, eliminating self-loops at each state. The four-station costs are checked independently by inclusion-exclusion. Work grows with the number of residual vectors times the support of the batch law. The proof of the general comparison above applies without enumerating those vectors.
