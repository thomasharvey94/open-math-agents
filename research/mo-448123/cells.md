# Testing a density integrator for conservation and negative cells

A smaller timestep can make a negative density rare without eliminating the possibility. In an example with cell density $x=0.01$, zero drift, and local driver variance rate $q=2$, changing the step from 0.005 to 0.0008 lowers the negative-step probability from about 15.73% to 0.00317%. This calculation concerns the diagonal square-root cell model.

For a positive density $x$, frozen drift $a$, and a correlated spatial driver with one-cell increment $R\sim N(0,hq)$, the Itô Milstein step is

$$x'= (\sqrt{x}+R/2)^2+h(a-q/4).$$

When $a\ge q/4$ the result is always nonnegative. Otherwise put $k=\sqrt{1-4a/q}$ and $t=2\sqrt{x/(hq)}$. The exact negative probability is $\Phi(k-t)-\Phi(-k-t)$. A timestep satisfying

$$h\le\frac{4x}{q\,(k+4)^2}$$

puts it below $\Phi(-4)<0.00003168$. Taking the smallest applicable limit across cells bounds the probability of any negative cell by the sum of their bounds, including when the cells' increments are correlated. This is a conditional bound for one step from the current state. For $q=0$ the update is deterministic and its sign follows from $x+ha$. The [replay](cells.py) evaluates the example. The [Lean statement](statements/mo-448123.lean) gives the full update, the bias of the proposed correction, and the strict-positivity criterion for the negative-step probability.

## A different check for a conservative face-flux model

Take three unit-volume cells in a line with impermeable outer boundaries, densities $(1,4,9)$, and independent unit-variance face drivers. Use the oriented incidence matrix $D$ with columns $(-1,1,0)^T,(0,-1,1)^T$. With arithmetic mean face mobilities $5/2$ and $13/2$, the conservative variance rate is

$$2D\,\operatorname{diag}(5/2,13/2)D^T
=\begin{pmatrix}5&-5&0\\-5&18&-13\\0&-13&13\end{pmatrix}.$$

Every face increment leaves one cell and enters another. Total mass has zero noise path by path. Multiplying the *cell* amplitudes of the constant-mobility driver $2DD^T$ by $\sqrt{\rho_i}$ instead gives the symmetric variance rate

$$\begin{pmatrix}2&-4&0\\-4&16&-12\\0&-12&18\end{pmatrix}.$$

Here total mass has variance rate 4. On any graph with unit face weights, the rate is $2\sum_{ij\ {\rm faces}}(\sqrt{\rho_i}-\sqrt{\rho_j})^2$. Finally, multiplying only the rows of $2DD^T$ by $\rho_i$ gives opposite off-diagonal entries $-2$ and $-8$ for the first pair of cells. A covariance matrix must be symmetric. These three checks distinguish the discretized models before choosing an integrator. The cellwise timestep formula above applies to the cell-amplitude model. A scheme for the conservative face model must account for its face-dependent diffusion fields.
