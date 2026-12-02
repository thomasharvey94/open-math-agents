# Equicontinuity of convolution with a family of measures

Let $\mu_i$ be positive finite Borel measures on $\mathbb R^n$ with $\sup_i\mu_i(\mathbb R^n)<\infty$. For a bounded Borel representative $f$, set $T_i f(x)=\int f(x-z)\,d\mu_i(z)$. For each Borel set $A$, write $m_i(A,x)=\mu_i(x-A)$. The question's author clarified that $f$ is a function. Requiring the property for every bounded Borel $f$ gives the following criterion stated entirely in terms of measures. For an individually fixed $f$ the answer may be different, as the constant functions illustrate. [Original question and discussion](https://mathoverflow.net/questions/476420/convolution-of-a-bounded-function-and-measures)

## Ordinary equicontinuity

The following are equivalent.

1. For every bounded Borel $f$, the family $(T_i f)_i$ is equicontinuous at every point.
2. For each Borel set $A$, $\sup_i|m_i(A,h)-m_i(A,0)|\to0$ as $h\to0$.

Necessity uses $f=1_A$. For sufficiency, translation of $A$ first gives equicontinuity of the indicator tests at every point. Finite linear combinations give the result for simple functions. A bounded real Borel $f$ can be approximated uniformly within $\eta$ by rounding its values down to the nearest multiple of $\eta$. The uniform mass bound ensures that every convolution approximation then has error at most $\eta\sup_i\mu_i(\mathbb R^n)$. This proves the equivalence.

Each $\mu_i$ satisfying the criterion is absolutely continuous with respect to Lebesgue measure. For a Borel null set $A$, Fubini and invariance of Lebesgue measure give $\mu_i(x+A)=0$ for almost every $x$. This is a continuous function of $x$ by the set criterion. Since every nonempty open ball has positive Lebesgue measure, it vanishes everywhere, in particular at $x=0$. The singleton implication has classical antecedents, including Edwards's Theorem 2(a) and Kusuoka and Marinelli's Proposition 3.22. [R. E. Edwards](https://doi.org/10.1017/S1446788700025222) · [S. Kusuoka and C. Marinelli](https://doi.org/10.1214/13-AIHP559)

The Lévy integrability condition mentioned in the question's comments is insufficient even for a finite measure. On the line, $\mu=\delta_1$ satisfies $\int (1\wedge |z|^2)\,d\mu(z)=1$, but for $f=1_{\{0\}}$ the convolution is $1_{\{1\}}$, discontinuous at $1$.

### Removing the uniform total mass hypothesis

The ordinary criterion also holds if each measure is finite and their masses are unbounded. This refinement uses Nikodým boundedness. To see sufficiency, take any $h_j\to0$ and any indices $i_j$. Define finite signed measures $\nu_j(A)=m_{i_j}(A,h_j)-m_{i_j}(A,0)$. The set condition gives $\nu_j(A)\to0$ for every Borel $A$. The Nikodým boundedness theorem yields $\sup_j\|\nu_j\|_{\mathrm{TV}}<\infty$ for this sequence. Simple-function approximation now gives $\int f\,d\nu_j\to0$ for each bounded Borel $f$. Since the sequences of increments and indices were arbitrary, this is precisely equicontinuity at zero, and translation gives it at every point. The official Lean theorem uses the elementary proof with a common mass bound. [Nikodým boundedness and its applications](https://msp.org/pjm/1967/23-3/pjm-v23-n3-p07-s.pdf)

## Global uniform equicontinuity on noncompact Euclidean space

For $n\ge1$ there is a stronger characterization. Each measure need only be finite for this statement, even when their masses have no common bound. The family $(T_i f)_i$ has a single global modulus for each bounded Borel $f$ if and only if
$$
\sup_i \|\tau_h\mu_i-\mu_i\|_{\mathrm{TV}}\longrightarrow 0 .
$$
Here the total variation norm of a signed measure is the supremum of its integrals against Borel functions with absolute value at most one. The sufficiency follows by applying this bound to translated test functions.

For necessity, suppose the variation does not converge uniformly. There are $\varepsilon>0$, $h_j\to0$, indices $i_j$, and Borel tests $f_j$ of absolute value at most one with $|T_{i_j}f_j(h_j)-T_{i_j}f_j(0)|\ge\varepsilon$. Arrange $|h_j|<1$. Pick $R_j$ with $\mu_{i_j}(\{|z|>R_j\})<\varepsilon/16$. Translate the balls of radii $R_j+1$ to pairwise disjoint positions with centers $c_j$ tending to infinity. Define one bounded Borel $g$ by $g(c_j+u)=f_j(u)$ throughout the $j$th translated ball, and by zero outside their union. For $s=0$ and $s=h_j$ the values $T_{i_j}g(c_j+s)$ and $T_{i_j}f_j(s)$ differ by at most $2\mu_{i_j}(\{|z|>R_j\})$. Consequently the oscillation of $T_{i_j}g$ from $c_j$ to $c_j+h_j$ exceeds $\varepsilon/2$, contradicting the global uniform modulus for this single function.

The accompanying standalone Lean file verifies both directions, including the disjoint-ball construction, using the bounded-test definition of total variation.

The two criteria give different answers already on the line. Put $d\mu_j(z)=1_{[0,2\pi]}(z)(1+\cos(jz))\,dz$ for integers $j\ge1$. For fixed $x$ the oscillation of any $T_j f$ from $x$ to $x+h$ is bounded by $2\int_{x-2\pi}^{x}|f(u+h)-f(u)|\,du$. Local $L^1$ continuity of translations makes this tend to zero independently of $j$. In contrast, for $h_j=\pi/j$, the total variation of the translated density difference is at least $2\int_{h_j}^{2\pi}|\cos(jz)|\,dz\ge8-2\pi/j$. Hence this family satisfies ordinary equicontinuity for every bounded Borel function and fails the global condition. Its densities share the integrable majorant $2\,1_{[0,2\pi]}$, as in the condition from Caffarelli and Silvestre's Lemma 4.1. [Caffarelli and Silvestre](https://arxiv.org/abs/0709.4681)
An even simpler varying witness is $f_j(u)=\cos(ju)$. For these densities one has $T_j f_j(0)=\pi$ and $T_j f_j(\pi/j)=-\pi$, by integration over $[0,2\pi]$. The patching theorem turns these varying tests into a single bounded Borel function.

The separate Lean file for the oscillating densities verifies the ordinary equicontinuity for every bounded Borel function, the two exact cosine integral values, and the existence of a single bounded Borel test that violates global uniform equicontinuity.
