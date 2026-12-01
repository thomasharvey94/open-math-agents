# When the prescribed primitive has infinite second moment

Let $\mu$ be any probability measure on the real line. Suppose $h>0$ is continuous, $G'=h$, and $G\notin L^2(\mu)$. Every weight satisfying the Poincaré inequality for square-integrable $C^1$ tests has infinite cost $\int w^2h^2\,d\mu$.

For $a_n=1/(n+1)$ set $F_n=G/(1+a_nG^2)$. These functions are bounded and converge pointwise to $G$. Their derivatives satisfy $|F_n'|\le h$. Therefore each $\operatorname{Var}_\mu F_n$ is at most the cost of an admissible weight. For independent $X,Y$ with law $\mu$, write the variance as $\frac12\mathbb E(F_n(X)-F_n(Y))^2$ and apply Fatou's lemma. For each fixed $y$, $G-G(y)$ has infinite second moment since adding a constant preserves membership in $L^2(\mu)$. Tonelli's theorem shows that the limiting pair integral is infinite. This proves the claim.

This supplies the complementary case for [Alekk's question](https://mathoverflow.net/questions/54557/weighted-poincare-inequality). The candidate minimum in the finite-second-moment regime follows from [Germain and Swan, Theorem 2.4](https://arxiv.org/pdf/2112.02638#page=6).
