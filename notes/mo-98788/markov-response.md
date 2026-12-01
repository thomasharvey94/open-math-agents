# Stationary expectations under a linear perturbation

Jeremy Voltz asks when the stationary expectations of $P_z=P+zQ$ depend analytically on $z$, and what the spectrum alone determines about the stationary law. The result below applies to every bounded measurable real observable on an arbitrary measurable state space. [Original question, CC BY-SA 3.0](https://mathoverflow.net/questions/98788)

Let $\mu_z$ be stationary probability measures for $P_z$ for all real $z$ in a neighborhood of zero. On the Banach space of bounded measurable functions with the supremum norm, write $\pi f=\int f\,d\mu_0$ and $Rf=(\pi f)\mathbf 1$. Suppose $P,Q$ are bounded operators and $1\notin\sigma(P-R)$. This hypothesis is equivalent to invertibility of $A=I-P+R$. Put $D=QA^{-1}$.

For every bounded measurable $f$ and every sufficiently small $z$,
\[
\int f\,d\mu_z=\pi(I-zD)^{-1}f
=\sum_{n=0}^{\infty} z^n\int D^nf\,d\mu_0 .
\]
The identity and convergent series hold wherever stationarity holds and $|z|\|D\|<1$. In particular the stationary expectation is real analytic at zero. Its first derivative is $\int Df\,d\mu_0$. If the base centered operator obeys $\|P-R\|<1$, the geometric series gives the required inverse. The spectral condition also covers centered operators of larger norm when $1$ is in their resolvent.

To prove the formula, write $\nu f=\int f\,d\mu_z$. Stationarity and normalization give $\pi A=\pi$ and $\nu A=\pi+z\nu Q$. Composing the second equation on the right by $A^{-1}$ gives $\nu(I-zD)=\pi$. The norm-convergent geometric series for $(I-zD)^{-1}$ gives the asserted coefficients. The bounded functions here are identified pointwise; no common dominating measure for the family $\mu_z$ is required.

The finite-state fundamental-matrix method goes back to Paul Schweitzer. Bernd Heidergott and Arie Hordijk develop Taylor series for stationary characteristics on general state spaces. These are existing perturbation results; the project contribution is a Lean proof of the stated bounded-operator criterion and its application to probability integrals. [Schweitzer, *Perturbation theory and finite Markov chains* (1968)](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/abs/perturbation-theory-and-finite-markov-chains/54711FB5422C990C727CA76252556620) · [Heidergott and Hordijk, *Taylor series expansions for stationary Markov chains* (2003)](https://research.vu.nl/files/1907622/taylorseriesexpansions.pdf)

## A fixed spectrum allows arbitrary stationary laws

Given any probability $\mu$, the transition kernel $K(x,\cdot)=\mu$ resets the state from $\mu$ every step. Applying $K$ sends every starting probability to $\mu$, so $\mu$ is its unique stationary law. Its operator $R_\mu$ has precisely the spectrum $\{0,1\}$ whenever bounded measurable functions distinguish at least two points. Indeed $R_\mu^2=R_\mu$, the constant function $1$ is a $1$-eigenvector, and centering any nonconstant bounded observable gives a nonzero $0$-eigenvector. This gives the same spectral set for every choice of $\mu$ on the fixed space.
