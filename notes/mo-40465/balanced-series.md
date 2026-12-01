# Evaluating the balanced-block series

Let $m\ge2$, $q=3^{2(m-1)}$, and $t=1/q$. In the signed path construction, a length-$j$ word of blocks balances exactly when $m$ divides $j$ and $j/m$ of its blocks are negative. Write $c_j=\binom{j}{j/m}$ in this case and $c_j=0$ otherwise. The generating value at $1/3$ is $v=3(\sum_{j\ge0}c_jt^j-1)$. Lean proves directly that $[\mathbb Q(v):\mathbb Q]=m$. The proof uses an elementary Cauchy integral to connect the convergent numerical series to its field degree. [Regular language construction](arbitrary-degree.md) · [Analytic Lean proof](BalancedSeries.lean) · [Irreducibility and field degree](DegreeIrreducible.lean)

On the complex unit circle the geometric series below converges uniformly, since $2t<1$:
$$\frac1{z-t(1+z^m)}=\sum_{j\ge0}\frac{t^j(1+z^m)^j}{z^{j+1}}.$$
The circle integral divided by $2\pi i$ picks out $c_jt^j$ from each term by the binomial theorem.

The intermediate value theorem gives a real $0<s<1$ with $s=t(1+s^m)$. Factor the denominator as
$$(z-s)\left(1-t\sum_{i=0}^{m-1}z^is^{m-1-i}\right).$$
On the closed unit disk the sum has norm at most $m$ and $mt<1$. The reciprocal of the second factor is holomorphic there, so Cauchy's formula evaluates the integral as $H=1/(1-tms^{m-1})$. The polynomial equation for $y=1/s$ is $y^m-qy^{m-1}+1=0$, and $(v+3)(my-(m-1)q)=3q$. The verified irreducibility and fractional linear field-degree lemmas now give the asserted degree of the actual series value.
