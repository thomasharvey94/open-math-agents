# The signed odd-length product in type B

Aaron Landesman's Theorem 1.2 proves the proposed product for every rank and every descent restriction, using the signed window of indices $-n,\ldots,0,\ldots,n$ and the convention $w(0)=0$. Landesman's $B_n^{I^c}$ is precisely the set with right descents contained in $I$. His $f_{n,I}$ is the product in the question, since each double factorial contributes the factors $1-t^{2s}$ from one gap. The paper also credits an independent proof by Brenti and Carnevale. [A. Stasinski's question, CC BY-SA 2.5](https://mathoverflow.net/questions/20626/) · [Landesman, *Australasian Journal of Combinatorics* 71 (2018), Theorem 1.2](https://ajc.maths.uq.edu.au/pdf/71/ajc_v71_p196.pdf#page=2)

**The role of zero.** If $[\pm n]$ is interpreted as the nonzero signed indices, the two statistics differ by exactly the number of odd positive positions $i$ with $w(i)<0$. Such a position contributes the inversion pairs $(-i,0)$ and $(0,i)$ in the full index set, or one after division by two. No other pairs change. For $n=1$ and $I=\{0\}$ the two signed permutations have lengths zero and one. The nonzero-only statistic vanishes on both of them and gives $1-1=0$, whereas the proposed product is $1-t$. Including the fixed zero gives $1-t$ as required. The [small exhaustive check](check-conventions.py) verifies the published convention for all 126 descent restrictions at ranks one through six. It independently compares the product, formed by clearing the denominator, with a sum over the actual signed permutations.

**A general criterion for the second question.** There is an elementary necessary and sufficient test if one takes the allowed base $a=-1$ and permits arbitrary statistics $f,g$. Let $P_I(t)$ be the prescribed polynomial. For each exact descent set $J$, compute the polynomial
\[
 Q_J(t)=\sum_{K\subseteq J}(-1)^{|J|-|K|}P_K(t),
\]
and let $N_J$ be the number of group elements having exactly that descent set. Write $b_{J,d}=[t^d]Q_J$. Then realizability is equivalent to
\[
 B_J=\sum_d|b_{J,d}|\le N_J,\qquad N_J-B_J\equiv0\pmod 2
\]
for every $J$. Necessity follows degree by degree by counting positive and negative terms. Conversely, assign $|b_{J,d}|$ elements in this class degree $d$ and the sign of $b_{J,d}$, then assign the remaining elements in opposite-sign pairs at any common degree. Take $f=0$ for positive and $f=1$ for negative. Subset inversion gives back every $P_I$ on summing the exact classes over $J\subseteq I$. The test constructs statistics, although additional restrictions such as prescribing $f$ to be Coxeter length would impose more conditions.

