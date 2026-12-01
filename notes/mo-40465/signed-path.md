# A regular matrix language with an algebraic irrational nullity series

A single regular language of symmetric tridiagonal integer matrices gives an algebraic irrational function. At rational arguments inside its disk of convergence its values generate every real quadratic number field. This answers both proposed rational-or-transcendental dichotomies in the negative. The matrix coefficients have absolute value at most two, and the automaton reads consecutive principal two-by-two windows. [Question by Łukasz Grabowski, CC BY-SA 3.0](https://mathoverflow.net/questions/40465/regular-languages-of-matrices-and-their-generating-functions)

Let a word $s_1,\ldots,s_m$ consist of signs, with $m\ge3$. Use the $(m-1)\times(m-1)$ matrix $L_s$ with
\[
(L_s)_{ii}=s_i+s_{i+1},\qquad (L_s)_{i,i+1}=(L_s)_{i+1,i}=-s_{i+1}.
\]
All other entries are zero. The answer uses the band covered by the diagonal windows, so each accepted window word describes one matrix. If a convention leaves extra entries outside those windows unrestricted, it does not give the finite counting problem described in the question.

**Finite automaton.** The eight legal windows are
\[
 W(a,b,c)=\begin{pmatrix}a+b&-b\\-b&b+c\end{pmatrix},\qquad a,b,c\in\{-1,1\}.
\]
Every window determines its triple. From the start, reading $W(a,b,c)$ sets the state to $(b,c)$. Subsequently the state $(a,b)$ permits exactly $W(a,b,c)$, and moves to $(b,c)$. All four pair states accept, while the initial and dead states reject. Thus accepted words of length $m-2$ correspond bijectively to sign words of length $m$, and hence to the distinct matrices $L_s$.

**Nullity.** Write $u_0=u_m=0$ and let $u_1,\ldots,u_{m-1}$ be the unknowns. The interior equation says that the flux $s_i(u_i-u_{i-1})$ is a constant $c$. Since $s_i^{-1}=s_i$, summing the increments gives
\[
 u_j=c\sum_{i=1}^j s_i,\qquad c\sum_{i=1}^m s_i=0.
\]
Conversely these formulas supply every solution. If the signs sum to zero then $u_1=cs_1$ distinguishes different $c$ and the nullity is one. Otherwise it is zero. This works over $\mathbb Q$, $\mathbb R$, or $\mathbb C$.

**Generating function.** For even $m=2j$ precisely $\binom{2j}{j}$ words contribute one, and odd lengths contribute zero. Since $m\ge3$, the answer is
\[
 F(x)=\sum_{j\ge2}\binom{2j}{j}x^{2j-1}
     =\frac{(1-4x^2)^{-1/2}-1-2x^2}{x}.
\]
The singularity at zero is removable. In particular $(1-4x^2)(1+2x^2+xF)^2=1$, and $F$ cannot be rational even over $\mathbb C(x)$: the right-hand side of $(1+2x^2+xF)^2=1/(1-4x^2)$ has a simple pole at $x=1/2$, whereas every square of a rational function has even order there.

**Rational evaluations.** At $x=1/3$ the series converges to $9/\sqrt5-11/3$. More generally, fix a squarefree integer $D>1$ and take a positive rational $t$ with $Dt^2<1$. Put
\[
 x=\frac{1-Dt^2}{2(1+Dt^2)},\qquad y=\frac{2t}{1+Dt^2}.
\]
Then $0<x<1/2$, $y>0$ and $1-4x^2=Dy^2$. The formula expresses $F(x)$ as a rational number plus a nonzero rational multiple of $\sqrt D$. Thus $\mathbb Q(F(x))=\mathbb Q(\sqrt D)$, all with this same six-state automaton (start, four pairs, dead).

The [complete Lean proof](proofs/mo-40465.lean) and its [statement](statements/mo-40465.lean) passed the project checker. They cover recognition of the actual matrix windows, sums of kernel dimensions over distinct matrices, the algebraic identity, nonrationality over the rationals, and the convergent real evaluation formula. The [executable check](window-check.py) independently computes exact matrix ranks through eleven signs. A [further construction](arbitrary-degree.md) gives every algebraic degree at the same rational argument, with the same window size and entry bound. Ara and Claramunt previously exhibited an algebraic irrational virtual $L^2$-Betti number for the lamplighter group, the motivating setting of the question. [Ara and Claramunt, 2021](https://doi.org/10.1007/s10801-021-01044-8)

