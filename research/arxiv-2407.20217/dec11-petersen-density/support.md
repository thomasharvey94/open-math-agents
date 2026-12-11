# Certifying a conditional search bound

The two reliability searches discard a whole box of candidate cable lengths when a single polynomial bound covers every allocation in it. The Lean theorem proves the implication for any finite set of free coordinates, with arbitrary lower and upper limits. Its only analytic input is concavity of the positive-degree root on the nonnegative orthant. [Formal proof](Support.lean) · [Petersen search](../dec11-petersen-finite/check.cpp) · [Competitor search](../dec11-other-residues/finite.cpp)

## Apply the theorem to a search node

1. Fix the coordinates already assigned by the search. Combine monomials that now have the same free-coordinate support to write $F(x)=\sum_S c_S\prod_{j\in S} x_j$ with nonnegative coefficients. Terms can have different degrees, including zero. Keep $k$ equal to the degree of the **original** polynomial.
2. For $n>0$ free coordinates whose nonnegative values must sum to $m$, set $b_i=m/n$, $V=n^kF(b)$ and $G_i=n^{k-1}\partial_i F(b)$. In the competitor search these are the variables shown as **value** and **deriv**.
3. Allocate the available mass in descending order of $G_i$, starting at the lower limits and stopping each coordinate at its upper limit. Call the resulting candidate $y$. For a marginal gradient $c$, the theorem requires $y_i$ at the upper limit if $G_i>c$ and at the lower limit if $G_i<c$. Any feasible division of mass across ties works.
4. Evaluate $W_y=kV+\sum_i G_i(ny_i-m)$. When $V>0$, the following exact integer test certifies $F(x)\le T$ for **every** feasible $x$ in the box:

   $$W_y^k \le k^k V^{k-1} n^k T.$$

The support inequality follows by restricting $F^{1/k}$ to the segment from $b$ to $x$ and differentiating at $b$. The proof establishes $W_x\ge0$ before raising to the $k$th power. Subtracting the marginal gradient from each $G_i$ shows $W_x\le W_y$, because all feasible vectors have equal total mass. These steps also apply to real allocations. Integer arithmetic suffices for the test when the coefficients, limits, remaining total and target are integers.

## Using the Lean declarations

The namespace is **NetworkSupport**. Pass $d=k-1$ to **prune_box**. Its input **conc** takes the root-concavity property of the specialized polynomial. For the cographic matroid applications, obtain that property from the homogeneous basis-polynomial root-concavity theorem and restriction to the affine slice with fixed coordinates. This external premise and the translation from graph cuts to monomial supports remain with the caller.

**conditional_barycentre** gives the supporting inequality directly for any single endpoint if only segment concavity is available. **greedy_box** proves the separate linear maximization statement. **zero_barycentre** handles $V=0$: when $m>0$, every monomial has positive value at $b$ before multiplication by its coefficient, so every coefficient must vanish. When $m=0$, nonnegativity forces the feasible vector to be zero. With no free coordinates the search directly compares the remaining constant to the target.

Run **bash check_support.sh** in this directory with the pinned mathlib installation. The script prints the Lean axioms of the main declarations. [Checker](check_support.sh)
