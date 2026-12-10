# A certified allocation for four unequal wireless links

With four units of available power, allocating $37/16$ to transmitter 1 and $27/16$ to transmitter 2 and leaving the other two silent achieves at least 2.72882 bits/s/Hz. No allocation across the four can reach 2.72884 bits/s/Hz. Thus a 2.72 target is feasible and a 2.73 target cannot be met for these coefficients. The feasible allocation is certified within 0.00001 bits/s/Hz of the optimum. This example models a sum-rate objective without any minimum-service requirement for individual users.

The interference matrix, with transmitters indexing rows and receivers indexing columns, is

$$\beta=\frac1{100}\begin{pmatrix}5&3&75&110\\8&12&65&140\\95&82&7&38\\109&115&61&18\end{pmatrix}.$$

## Reproducing the bound

Write $D_i(x)=1+\sum_j\beta_{ji}x_j$, $N_i(x)=D_i(x)+x_i$ and $R(x)=\prod_i N_i(x)/D_i(x)$. The rate in bits/s/Hz is $\log_2 R(x)$. Scaling any nonzero power vector upwards strictly improves the rate until the budget is exhausted. This follows because $c x_i/(1+c\sum_j\beta_{ji}x_j)$ is strictly increasing in $c$ when $x_i>0$. Consequently it suffices here to cover the simplex $\sum_i x_i=4$, $x_i\ge0$.

On a cell with vertices $v_j$, write $x=\sum_j\lambda_j v_j$ in nonnegative barycentric coordinates with $\sum_j\lambda_j=1$. The affine numerator and denominator factors are $\sum_j\lambda_j N_i(v_j)$ and $\sum_j\lambda_j D_i(v_j)$. Expanding their products gives homogeneous polynomials with strictly positive coefficients $a_\alpha$ and $b_\alpha$. Their ratio is a weighted average of $a_\alpha/b_\alpha$, with weights proportional to $b_\alpha\lambda^\alpha$. The largest coefficient ratio therefore bounds every feasible point in the cell. The shared multinomial factors in the usual Bernstein coefficients cancel. This is an application of the simplicial rational Bernstein enclosure. [Titi, Hamadneh and Garloff](https://www-home.htwg-konstanz.de/~garloff/Titi_Hamadneh_G.pdf)

The [replay](power_simplex.py) bisects the longest edge of the cell with the largest remaining upper bound. The resulting two closed simplices cover the parent. It keeps the best attained vertex or midpoint and discards a cell only if its bound is already no larger than that attained value. All comparisons use exact rational numbers. Across 45 examined cells it obtains

$$\frac{5398847}{814407}\le\max R\le\frac{250432762721911}{37777123438911}.$$

The two endpoint logarithms are approximately 2.7288294654 and 2.7288385582. With rational input this method also applies after triangulating a bounded feasible polytope from other joint linear power constraints. On any such polytope the resulting global rate ceiling can be combined with a concave pointwise majorant by taking their minimum. Run `python power_simplex.py` to reproduce the bounds.
