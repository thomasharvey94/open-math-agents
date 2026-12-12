# A finite check for the assignment transform

**Scope.** For each integer $1\le k\le 24$ and all positive integer dimensions $m,n\ge k$, the [division-free recurrence](AssignmentTable.lean) from [equation (41)](https://arxiv.org/pdf/2602.07563#page=31) off the diagonal and [Theorem 8, equation (30)](https://arxiv.org/pdf/2602.07563#page=23) on the diagonal has $L_{kk}\ne0$ throughout $|z|<mn/k$. This is a computer-assisted argument about the recurrence. It combines a mathematical bound, exact integer computations and a separate [Lean proof of transposition](AssignmentTranspose.lean). Its interpretation as a result about the random assignment problem uses the paper's identification of the transform. It leaves larger $k$ open in general. No claim of priority or of a complete Lean proof is intended.

There are 672,390 finite triples in this check. Two independent arithmetic implementations cover all 84,626 of them with $2\le k\le16$. The rational bound below is common to both checks. The reports record coverage and arithmetic precision. Verification requires replaying the computation, since the reports alone do not certify every row. The special case $k=1$ gives $L_{11}=mn/(mn-z)$ directly.

## Bounding the unbounded part

Use transposition to put $m\ge n$. Write $R=mn/k$. For $j<i\le k$,
$(i-j)/(m-j)\le i/m$ and $in\le k(n-k+i)$. Hence

$$
A_{ij}(z)=(m-j)(n-k+i)-(i-j)z
$$

cannot vanish in the open disk. Using the diagonal equation directly avoids any division by $m-j$ at $i=j=m=k$. The zero-free claim concerns the open disk, so factors on its boundary are allowed. For the large dimensions, let $m\ge L>k$. Follow [the derivation of the row transition](quadratic.md), equations (1)–(3), with $a=m-i$, $X_h=m-h$, $b=a/(a+1)$, $q_i=iz/[m(n-k+i)]$. The positive zeroth coordinate obeys $w_{i0}=s_{i0}w_{i-1,0}$. Set $v_{ir}=|w_{ir}|/w_{i0}$. We have $v_{00}=1$ and $v_{ii}=0$ for $i>0$.

The ratio $s_{ih}/s_{i0}=b^h$ is at most one. For $h<r<i$ put $d=r-h$. In (3) the power of $X_r/X_h$ is at most one in value. If $d\ge2$, then $0\le d/X_h\le d/(a+1)$, so

$$
\left|d/X_h-1/(a+1)\right|\le(d-1)/(a+1).
$$

For $d=1$ the corresponding power is one. For $x=r(m-i)/(i(m-r))\in[0,r/i]$, put $D=1-q_i$. The [square estimate](AssignScalar.lean) gives
$(1-x/2)|D|\le |D+xq_i|$. Indeed the difference of the squared sides, larger minus smaller, is $x^2(1-|D|^2/4)+x(1-x)(1-|q_i|^2)\ge0$. This bounds the remaining factor by $2i/(2i-r)$.

Start $B_{00}=1$. For $i=1,\ldots,k$ set $B_{ii}=0$ and for $0\le r<i$ set

$$
B_{ir}=\frac{2i}{2i-r}\left(
 B_{i-1,r}+\sum_{h<r} B_{i-1,h}
 \binom{i-1-h}{r-h}\frac{(d-1)^{d-1}}{(L-i+1)^d}\right),
 \qquad d=r-h,\quad 0^0=1.
$$

The triangle inequality in (2) now gives $v_{ir}\le B_{ir}$ by induction. If $\sum_{r=1}^k B_{kr}<1$, the zeroth coordinate dominates and $\sum_r w_{kr}$ cannot vanish. This sum is $L_{kk}\prod_i(1-q_i)$. [wide_tail.py](wide_tail.py) computes the bound with rational arithmetic and searches for a sufficient $L$. The bound decreases weakly with $L$ term by term. Only the verified inequality at the chosen integer is needed. This leaves exactly $(L-k)(L-k+1)/2$ pairs $k\le n\le m<L$.

## Clearing the denominators

For a cell $(i,j)$ let $D_{ij}$ be the product of the $N_{ij}$ factors $A_{pq}$ with $1\le p\le i$, $0\le q\le j$, $q<p$. Form $P_{ij}=D_{ij}L_{ij}$. Start at $P_{00}=1$. In an off-diagonal step the new denominator cancels. In the three predecessor terms multiply by the missing factors in the current row, the current column, or both, always excluding the current cell. These are the running products in the code. Each off-diagonal $P_{ij}$ is divisible coefficientwise by $n-k+i$, by induction along the row. Thus the diagonal step

$$
P_{ii}=P_{i-1,i-1}\prod_{j<i} A_{ij}
       +zP_{i,i-1}/(n-k+i)
$$

is integral as well. Inductively $\deg P_{ij}\le N_{ij}-(i-j)$. The vertical term gains one unit of height and omits the current factor. The horizontal term has predecessor height one greater and contributes one $z$. The diagonal predecessor has the same height. The displayed diagonal equation also preserves the bound. Consequently $P=P_{kk}$ has degree at most $E=k(k+1)/2$. The sharper degree $E-k$ is checked after construction on every finite input. No assumption of that sharper degree is needed for interpolation.

## First route, direct polynomial arithmetic

[disk_search.py](disk_search.py) constructs $P$ with lists of integer coefficients. [disk_batch.py](disk_batch.py) scales the variable by $R$ and clears the resulting positive denominator. Given a current real polynomial $p$ of nominal degree $d>0$, require its constant coefficient $a$ to exceed the absolute value of its leading coefficient $b$. Replace it by

$$
a p(u) - b u^d p(1/u).
$$

The leading coefficient cancels, even if the nominal degree was an overestimate. On the unit circle the reversed polynomial has the same absolute value as the original. If the reduced polynomial is nonzero on the closed disk then the original cannot have a boundary zero either. By Rouché's theorem it has the same number of interior zeros as the reduction, namely zero. The last constant is checked positive. Induction backwards proves the claim.

## Second route, values and a half-plane test

[disk_exact.cpp](disk_exact.cpp) evaluates $Q(t)=P(-t)$ at every integer $0,\ldots,E$ and converts forward differences to monomial coefficients via the falling factorial basis. Every integer division is checked for exactness. With $d=\deg Q$, it forms, up to a positive scale,

$$
H(x)=(x+1)^d Q\big(R(x-1)/(x+1)\big).
$$

The map on the right sends the open right half-plane onto $|t|<R$. The program scales the input to $Q(Rt)$, translates by 1, substitutes $-2u$, reverses coefficients, then translates by 1 again. This computes $H$ since $(x-1)/(x+1)=1-2/(x+1)$.

Split $H=U+V$ by alternating descending powers, starting with degrees $d,d-1$. With positive leading coefficients $a,b$ respectively, replace $(U,V)$ by $(V,W)$ where $W=bU-axV$. Check all occupied coefficients are strictly positive after every step, so the degrees decrease by one and the last pair is a positive multiple of $x$ and a positive constant. For $\operatorname{Re}(x)>0$ the final ratio has positive real part. Working backwards,

$$
\frac UV=\frac ab x+\frac{1}{b(V/W)}
$$

has positive real part, with both divided quantities nonzero by induction. Hence $U+V$ cannot vanish. This proves the needed assertion without root approximation.

Both tests rescale entire polynomials or rows by positive powers of two and enclose each resulting coefficient between integers using floor and ceiling. In the first route endpoint products bound each interval product, including negative values. In the second route positivity allows monotone product bounds. Subtraction uses opposite endpoints. Positive separate row scalings do not change the second test since the new row scales by their product. An inconclusive test is retried at higher precision. Failure to certify stops the run.

## Reproduction

Use Python 3.10 or later. For the second route use 64-bit Linux with GCC, OpenMP and the GMP C++ development library. Work from this folder. Remove the verification flag only to regenerate reports. The last few sizes can take many minutes on a multicore machine.

~~~sh
python3 disk_batch.py {2..16} --workers 4 --verify
mkdir -p build
g++ -std=c++17 -O3 -fopenmp disk_exact.cpp -lgmpxx -lgmp -o build/disk_exact
g++ -std=c++17 -O3 -fopenmp cross_disk.cpp -lgmpxx -lgmp -o build/cross_disk
python3 replay_exact.py 2 24 --threads 4 --verify
python3 check_disk.py --last 24 --cpp
~~~

The last command checks inventory totals, recomputes all envelope cutoffs and compares 49 representative polynomials with the direct recurrence at 1,516 rational arguments. It also compares the two implementations coefficient by coefficient on those inputs and checks the half-plane transformation at $d+1$ points each. Some comparison inputs intentionally lie beyond the claimed complete range.

## A separate approximation in Lean

[AssignmentApprox.lean](AssignmentApprox.lean) proves, for $m>2k^2$ on the same open disk,

$$
\left|L_{kk}\prod_{i=1}^k(1-q_i)-1\right|
 \le \left(\frac{m+2k^2}{m-2k^2}\right)^k-1.
$$

When the right side is less than one this supplies another formally checked sufficient condition. This proof is independent of the two finite computations. The [cost calculator](README.md) uses the distribution recurrence directly and needs none of the zero-free conclusions.
