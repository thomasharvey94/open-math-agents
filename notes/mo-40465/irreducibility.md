# An elementary degree certificate for the signed path construction

Let $m\ge2$ and let $q>m$ be an integer. The polynomial $P(Y)=Y^m-qY^{m-1}+1$ is irreducible over $\mathbb Q$. This suffices for the regular-language construction at $x=1/3$, where $q=3^{2(m-1)}$. The following argument uses the product and sum of the roots, each counted with its multiplicity.

For a root $z$ with $|z|\ge1$, the equation $z^{m-1}(q-z)=1$ gives $|q-z|\le1$, hence $\operatorname{Re}(z)\ge q-1$. Every other root has real part greater than $-1$. By Gauss's lemma, a proper factorization over $\mathbb Q$ gives two monic integer factors of positive degrees. Both constant terms have absolute value one, since their product is $P(0)=1$. The absolute values of the roots of each factor therefore multiply to one, so each factor has at least one root of absolute value at least one.

Counting one such root in each factor and bounding the other $m-2$ real parts below by $-1$ yields $\operatorname{Re}(\sum z)\ge 2(q-1)-(m-2)=2q-m$. The sum of the roots is $q$, which contradicts $q>m$. Consequently every root in a characteristic-zero field generates an extension of degree exactly $m$ over $\mathbb Q$.

For the generating-function value $v=F_m(1/3)$ and auxiliary root $y$, the identities $T=q/y$, $H=T/(m-(m-1)T)$ and $v=3(H-1)$ give

$$ (v+3)(my-(m-1)q)=3q. $$

This identity makes both denominators nonzero and can be solved in either direction by rational operations. Thus $\mathbb Q(v)=\mathbb Q(y)$. The Lean file establishes the exact degree of $v$ from the displayed polynomial and fractional-linear equations. The analytic and combinatorial derivation of the equations appears in the construction note. [Lean proof](DegreeIrreducible.lean) · [Signed path construction](../../run-114/arbitrary-degree.md) · [Original MathOverflow question](https://mathoverflow.net/questions/40465)
