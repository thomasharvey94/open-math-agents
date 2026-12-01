# Optimal weight in the one-dimensional Poincaré inequality

Let the probability law have positive density $\rho$ on $\mathbb R$. Let $h>0$ be continuous and $G(x)=\int_0^x h(t)\,dt$, with $G\in L^2(\pi)$. For the Poincaré inequality on the natural absolutely continuous finite-energy test class, the minimum of $\int w^2h^2\,d\pi$ is $\operatorname{Var}_\pi(G)$. An attaining weight is
\[
 w_0(x)^2=\frac{\int_x^\infty (G(t)-\mathbb E_\pi G)\rho(t)\,dt}{h(x)\rho(x)}.
\]
Adding a constant to $G$ leaves the formula unchanged. The coefficient convention in the source uses $w^2$. Some references call the whole energy coefficient the weight. [Question by Alekk, CC BY-SA 4.0](https://mathoverflow.net/questions/54557/weighted-poincare-inequality)

Write $K(x)$ for the numerator. For independent $U,V$ with law $\pi$,
\[
K(x)=\int_{u\le x<v}(G(v)-G(u))\,d\pi(u)\,d\pi(v).
\]
To check the equality, expand the two terms over the adjacent half-lines and use $\pi(\mathbb R)=1$. Monotonicity of $G$ gives $K\ge0$.

For $u<v$, Cauchy–Schwarz applied on $[u,v]$ gives
\[
(f(v)-f(u))^2\le (G(v)-G(u))\int_u^v f'(x)^2/h(x)\,dx.
\]
Integrating over $u<v$ gives $\operatorname{Var}_\pi(f)$ on the left. Tonelli's theorem gives $\int f'(x)^2 K(x)/h(x)\,dx$ on the right. Equality holds for $f=G$. Applying any admissible Poincaré inequality to $G-\mathbb E_\pi G$ now gives the same value as a lower bound on its cost. In the standard Gaussian example with $h=1$, integration of $t\rho(t)=-\rho'(t)$ gives $w_0=1$.

This is a specialization of the Papathanasiou bound in Germain and Swan, Theorem 2.4, with their decreasing test function chosen as $-G$. Ernst, Reinert and Swan give the underlying covariance inequality in Theorem 3.5 and Corollary 3.7. Kochubei and Tanguy supplied literature leads in earlier answers to the question. [Germain and Swan](https://arxiv.org/pdf/2112.02638#page=6) · [Ernst, Reinert and Swan](https://arxiv.org/pdf/1906.08372#page=19) · [Kochubei's answer](https://mathoverflow.net/a/61646) · [Tanguy's answer](https://mathoverflow.net/a/334285)

The Lean theorem quantifies over square-integrable continuously differentiable tests and permits infinite energy. The interval argument above also applies to locally absolutely continuous tests with finite energy.
