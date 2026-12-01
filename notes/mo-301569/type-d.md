# Robinson–Schensted for even signed permutations

Use an ordered pair of standard Young bitableaux of the same ordered shape $(\lambda^+,\lambda^-)$ and impose the single condition that $|\lambda^-|$ be even. In each bitableau the two components together contain $1,\dots,n$ exactly once. This describes the elements of $D_n$ explicitly. It is the even-color restriction of the classical signed Robinson–Schensted correspondence. [Question by tony su, CC BY-SA 4.0](https://mathoverflow.net/questions/301569/how-to-represent-the-even-signed-permutations-by-young-tableaux) · [Pietraho on the signed correspondence](https://tildesites.bowdoin.edu/~tpietrah/PAPERS/paper2.pdf)

Read the signed permutation $w_1,\ldots,w_n$ in position order. Insert $|w_i|$ by ordinary row insertion in $P^+$ if $w_i>0$ and in $P^-$ if $w_i<0$. Put $i$ in the new box in the matching component of $Q$. The two ordered shapes agree. The negative component acquires precisely one box per negative entry, proving the parity condition.

For the inverse, process $i=n,n-1,\ldots,1$. In the component of $Q$ containing $i$, remove the box labelled $i$. It is an outer corner. Use that same box for reverse row insertion in the matching component of $P$. The ejected integer is $|w_i|$ and the component recovers its sign. The ordinary inverse insertion theorem guarantees that these procedures undo one another. This also proves that no further condition on the tableau fillings is needed.

For $w=(-4,3,-1,5,2)$ the tableaux, with rows separated by semicolons, are

| | Positive | Negative |
|---|---|---|
| $P$ | $(2,5);\ (3)$ | $(1);\ (4)$ |
| $Q$ | $(2,4);\ (5)$ | $(1);\ (3)$ |

The negative shape has two boxes. More generally, for $n\ge1$ the number of allowed pairs is $\sum_{k\text{ even}}\binom nk^2 k!(n-k)!=2^{n-1}n!$: choose the negative position labels and value labels independently and apply ordinary Robinson–Schensted to both components. The accompanying program implements insertion and reverse insertion; it checks every even signed permutation through $n=6$. [Executable verification](bitableaux.py)

For a correspondence tied to type-D crystal representations, Lecouvey constructs a different insertion on type-D tableaux. Darij Grinberg pointed to that reference in the original discussion and credited Travis Scrimshaw. The bitableau construction above answers the requested encoding of group elements. [Lecouvey, *Schensted-type correspondences and plactic monoids for types B and D*](https://arxiv.org/abs/math/0211444)

