# Reusing the Moore–Penrose inverse after deleting columns

For Jason DeVita's problem, start with the original complex matrix and its Moore–Penrose inverse. Move the column to be deleted to the first position and make the corresponding row permutation in the inverse. Write the resulting matrices as $A=[a\ B]$ and $A^\dagger=[d^*;G]$, where $d^*$ is the first row. Put $\lambda=1-d^*a$. Cline's algorithm gives

$$B^\dagger=\begin{cases}G+\lambda^{-1}(Ga)d^*,&\lambda\ne0,\\ G-(d^*d)^{-1}(Gd)d^*,&\lambda=0.\end{cases}$$

The branch with $\lambda\ne0$ applies exactly when the column $a$ belongs to the span of the retained columns. The second branch applies when deleting $a$ lowers the rank by one. Its denominator $d^*d$ is strictly positive. Each update requires one matrix–vector multiplication, one outer product and scalar or entrywise operations. For a dense $m\times n$ input this costs $O(mn)$ complex arithmetic operations. Repeating the rule on the unwanted columns, with the other indices kept in order, produces the pseudoinverse for any selected subset, even the empty subset. The cost of $k$ deletions is $O(mkn)$ using the initial column count $n$. These bounds describe exact arithmetic. A floating-point implementation must decide numerical rank and handle a small pivot with appropriate care.

## Verification from the defining equations

Write $P=AA^\dagger=ad^*+BG$, $V=Ga$ and $S=GB$. The four Penrose equations give $Pa=a$, $PB=B$, $d^*P=d^*$ and $GP=G$. The Hermitian symmetry of $A^\dagger A$ shows $d^*B=V^*$, $S^*=S$ and $d^*a\in\mathbb R$. Two useful consequences are $BV=\lambda a$ and $SG=G-Vd^*$.

When $\lambda\ne0$, the proposed $Z=G+Vd^*/\lambda$ satisfies $BZ=P$ and $ZP=Z$. Its other product $ZB=S+VV^*/\lambda$ is Hermitian as well. These identities give all four Penrose equations for $B,Z$, and $a=B(V/\lambda)$ exhibits the retained-column dependence.

When $\lambda=0$, $BV=0$ implies $V^*V=d^*BV=0$, so $V=0$ and $d^*B=0$. Here $d^*a=1$, ruling out both $d=0$ and membership of $a$ in the range of $B$. Write $h=d^*d$. The identity $Pd=d$ yields $BGd=d-ha$. For $Z=G-(Gd)d^*/h$ one now has $ZB=S$, $SZ=Z$ and $BS=B$. Moreover $BZ=P-dd^*/h$ is Hermitian. These identities again imply the four defining equations. The Moore–Penrose inverse is unique.

Wang and Zhang record the deletion rule for original, uncentered matrices in Lemma 2, crediting Cline. Project contributor `davidNbreslauer` identified this reference in the board discussion. The contribution here is a formal proof of the known rule, both rank branches and composition over arbitrary deletion sequences. [Question by Jason DeVita, CC BY-SA 3.0](https://mathoverflow.net/questions/72360) · [Wang and Zhang, *Online Updating the Generalized Inverse of Centered Matrices*, Lemma 2](https://cdn.aaai.org/ojs/8027/8027-13-11555-1-2-20201228.pdf#page=1) · [R. E. Cline, *Representations for the Generalized Inverse of a Partitioned Matrix*](https://doi.org/10.1137/0112050)
