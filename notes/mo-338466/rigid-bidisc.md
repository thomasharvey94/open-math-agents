# An admissible union in the rigid bidisc

**The union is admissible. Its two indicated members do not form an admissible covering.** Let $K$ be a $p$-adic field, let $X=\operatorname{Sp}K\langle T_1,T_2\rangle$, and put $W=\{|T_1|<1\}\cup\{|T_2|=1\}$. David Loeffler observed the diagonal obstruction to the proposed covering. Will Sawin suggested using powers of $T_1$ to prove admissibility of the union. The uniform bound below supplies the finiteness step. [Original question, CC BY-SA 4.0](https://mathoverflow.net/questions/338466/is-this-subset-of-a-rigid-space-an-admissible-open) · [Sawin's comment](https://mathoverflow.net/questions/338466/is-this-subset-of-a-rigid-space-an-admissible-open#comment847042_338466)

Choose a uniformizer $\pi$. For $n\ge1$ use the pair of rational affinoid domains
$$
 A_n=\{|T_1|^n\le|\pi|\},\qquad
 B_n=\{|\pi|\le|T_2|,\ |T_1|^n\le|T_2|\}.
$$
The denominator $T_2$ in $B_n$ and the numerator $\pi$ generate the unit ideal. The union of each pair is exactly $\{|T_1|^n\le\max(|T_2|,|\pi|)\}$. These sets increase with $n$ and exhaust $W$.

Take any affinoid test map $Y=\operatorname{Sp}A\to X$ landing in $W$. Write $f,g$ for the pullbacks of $T_1,T_2$. We can replace $A$ by its reduction modulo nilpotents for the pointwise inequalities. Its canonical reduction $\widetilde A=A^\circ/A^{\circ\circ}$ is a finite type algebra over the residue field. Every closed point of $\widetilde A$ lifts to a rigid point of $Y$, and a power-bounded function reduces to zero at the closed point exactly when it has absolute value strictly less than one at a lift. Since $|g(y)|<1$ implies $|f(y)|<1$, every maximal ideal of $\widetilde A$ containing $\widetilde g$ also contains $\widetilde f$. The Nullstellensatz gives $\widetilde f\in\sqrt{(\widetilde g)}$. These are the standard canonical reduction facts for strict affinoids over a discretely valued field. [Berkovich, §2.3](https://indico.ictp.it/event/a08178/session/4/contribution/2/material/0/0.pdf) · [Canonical reduction on rigid points, Prop. 3.5.1](https://spectrum.library.concordia.ca/id/eprint/984074/1/Colo%CC%80_MSc_F2018.pdf)

Lift a relation $\widetilde f^s=\widetilde g\widetilde h$, $s\ge1$, to $f^s=gh+e$, with $h$ power-bounded and $\|e\|_{\rm sup}=r<1$. Then $|f(y)|^s\le\max(|g(y)|,r)$ on all of $Y$. Choose $m\ge1$ with $r^m\le|\pi|$. Since $|g|\le1$, this gives
$$
 |f(y)|^{sm}\le\max(|g(y)|,|\pi|)\quad\text{for every }y\in Y.
$$
Thus the inverse images of the single pair $A_{sm},B_{sm}$ form a finite affinoid cover of $Y$. The affinoid test for the strong G-topology proves the claimed admissibility. [Definition of the affinoid test](https://www.math.uni-bonn.de/people/heuer/lecture_notes.pdf)

Finally pull the proposed two-member cover back along the diagonal closed disc. Any affinoid subdomain contained in $\{|T|<1\}$ has $\sup|T|<1$ by maximum modulus. Finitely many such subdomains therefore miss some rigid point with $|T|=|\pi|^{1/j}<1$ for sufficiently large $j$, while every subdomain contained in $\{|T|=1\}$ also misses that point. A root of $T^j-\pi$ supplies the required point over a finite extension. Thus the diagonal cover has no finite affinoid refinement.

The companion Lean proof verifies the uniform exponent from the canonical reduction hypotheses. The surrounding rigid-geometric facts and the diagonal argument are supplied above. [Lean uniform exponent proof](UniformPower.lean)

