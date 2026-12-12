# A quadratic threshold for the assignment recursion

**Claim.** If $1\le k\le\min(m,n)$, $m\ge4k^2$, and $|z|<mn/k$, the
division-free [table](AssignmentTable.lean) has $L_{k,k}\ne0$. This is a
paper proof with independent exact-arithmetic checks. The separately
[Lean-checked cubic bound](wide.md) does not depend on the argument here.

Use $t_i=z/[m(n-k+i)]$, $q_i=it_i$, $D_i=1-q_i$, and
$V_{ij}=m^{i-j}L_{ij}\prod_{\ell=1}^iD_\ell$. As in the cubic proof,
$|q_i|<1$. Put $V_{ij}=0$ outside $0\le j\le i$.
Since $m>k$, dividing the row equation by $m-j$ is legitimate. It gives

$$
\left(1-\frac{m(i-j)}{m-j}t_i\right)V_{ij}
 -(i-j+1)t_i V_{i,j-1}
 =D_i\left[\frac{m}{m-j}V_{i-1,j}+V_{i-1,j-1}\right]. \tag{1}
$$

In particular this includes $j=i$ by the original diagonal equation.

## Diagonalization

For a given row $i\ge1$ let $a=m-i$, $b=a/(a+1)$, and $X_j=m-j$.
Scale the entries by $g_{ij}=V_{ij}/\alpha_{ij}$, where

$$
\alpha_{ij}=\frac1{(i-j)!(m-j-1)![m(m-i)]^j}.
$$

In the product $B S_i A$ below, $B$ is on the current row, $S_i$ has $i+1$ rows and $i$ columns, and the rightmost $A$ acts on the previous row with indices $0,\ldots,i-1$.

The following lower triangular matrices, restricted to indices $0,\ldots,i$,
are inverses, with entries zero above the diagonal.

$$
A_{jh}=\frac{X_h^{j-h}}{(j-h)!},\qquad
B_{rj}=\frac{X_j(-X_r)^{r-j}}{X_r(r-j)!}.
$$

Indeed, set $d=r-h>0$. In the sum for $(BA)_{rh}$ replace $X_j$ by
$X_h-(j-h)$. The binomial theorem gives
$X_h[(X_h-X_r)^d-d(X_h-X_r)^{d-1}]/(X_r d!)=0$.
The diagonal entries of $BA$ are one. Define

$$
c_{ir}=\alpha_{ii}\frac{X_r^{i-r}}{(i-r)!},\qquad
w_{ir}=c_{ir} (B g_i)_r.
$$

These definitions also work at $i=0$ and give $w_{00}=1$. Since $AB=I$,
$V_{ii}=\sum_{r=0}^i w_{ir}$.

After dividing (1) by $\alpha_{ij}$, the left side is the product of a
lower bidiagonal matrix with $g_i$. Its diagonal at $j$ is
$d_{ij}=1-m(i-j)t_i/X_j$ and the subdiagonal at $j>0$ is
$-mat_i/X_j$, where the product $ma$ means $m(m-i)$.
The rows of $B$ are left eigenvectors with eigenvalues $d_{ir}$. To check,
for $j<r$ substitute
$B_{r,j+1}/B_{rj}=-(r-j)X_{j+1}/(X_j X_r)$ into the two terms of column $j$.

The right side divided by $D_i\alpha_{ij}$ is $(S_i g_{i-1})_j$, with
diagonal $m(i-j)b^j/X_j$ for $j<i$ and subdiagonal
$ma b^{j-1}/X_j$ for $j>0$. Thus

$$
d_{ir} w_{ir}=D_i\sum_{h=0}^{i-1} M_{irh} w_{i-1,h},\qquad
M_{irh}=\frac{c_{ir}}{c_{i-1,h}}(B S_i A)_{rh}. \tag{2}
$$

## Exact transition and its bound

Write $s_{ih}=b^{1-i+h}$. Then $M_{ihh}=s_{ih}$ and $M_{irh}=0$
when $r<h$ or $r=i$. When $h<r<i$ and $d=r-h$,

$$
\frac{M_{irh}}{s_{ih}}=
-\frac{\binom{i-1-h}{d}}{a+1}
 \left(\frac{X_r}{X_h}\right)^{i-r-1}
 \left(\frac d{X_h}-\frac1{a+1}\right)^{d-1}. \tag{3}
$$

For verification, put $Z=bX_h$. Expanding $B S_i A$ by the two diagonals
of $S_i$ gives, for $d>0$,

$$
(BS_i A)_{rh}
 =\frac{mb^h}{X_r d!}\left[
 (i-h)(Z-X_r)^d+d(a-Z)(Z-X_r)^{d-1}\right].
$$

The first diagonal contributes the term with $i-h$ and the term with
$-dZ$. The second contributes the term with $da$. The bracket simplifies
to $-(i-r)X_h(Z-X_r)^{d-1}/(a+1)$. This also gives zero at $r=i$.
Insert $\alpha_{ii}/\alpha_{i-1,i-1}=b^{1-i}/m$ and the factorials in
$c_{ir}/c_{i-1,h}$ to obtain (3). The diagonal case follows directly.

Both $d/X_h$ and $1/(a+1)$ lie in $[0,d/a]$. Also $X_r/X_h\le1$.
Since $d^{d-1}/d!\le3^{d-1}$ for $d\ge1$ (the ratio of consecutive
terms is $(1+1/d)^{d-1}\le e$), use
$\binom{i-1-h}{d}\le(i-1)^d/d!$ to obtain

$$
\left|\frac{M_{irh}}{s_{ih}}\right|
 \le \frac{i-1}{a}\left(\frac{3(i-1)}{a}\right)^{d-1}.
$$

For $k\ge2$ set $R_i=k/i$ for $i\ge1$ and $R_0=1$. The weighted
off-diagonal column mass is bounded by a geometric sum,

$$
\sum_{r>h}\frac{|M_{irh}|}{s_{ih}}R_{i-1}^{r-h}
 \le\frac{k}{m-i-3k}\le\frac1{2k}.
$$

For $k=1$ this sum is empty, giving the same bound.

## The constant coefficient dominates

Write $d_{ir}=1-q_i+q_i x$ with $x=r(m-i)/(i(m-r))\in[0,r/i]$.
In particular $d_{ir}\ne0$. The [scalar inequality](AssignScalar.lean)
$|D_i/d_{ir}|\le1+x$ implies

$$
|D_i/d_{ir}| R_i^r\le R_{i-1}^r\quad(i>1).
$$

Indeed $(1+r/i)((i-1)/i)^r\le1$ by Bernoulli's inequality.
At $i=1$ only $r=0$ has a nonzero contribution, so no inequality for
$r=1$ is needed.

The zeroth coordinate satisfies $w_{i0}=s_{i0}w_{i-1,0}>0$. Define
$N_i=\sum_{r=0}^i |w_{ir}|R_i^r/w_{i0}$. Applying (2), then summing down
each column with weight $R_{i-1}^{r-h}$ and using $s_{ih}\le s_{i0}$, gives

$$
N_i\le (1+1/(2k))N_{i-1},\qquad N_0=1.
$$

Thus $N_k\le e^{1/2}<2$. Since $R_k=1$, the nonconstant terms in
$V_{kk}=\sum_r w_{kr}$ have total magnitude less than $w_{k0}$.
In particular $V_{kk}\ne0$, so $L_{kk}\ne0$.

## Independent checks

The script [check_quadratic.py](check_quadratic.py) checks the matrix
inverse and (3) with exact fractions, then compares (2) against the original
table on Gaussian rational inputs. Run it with Python and SymPy.
