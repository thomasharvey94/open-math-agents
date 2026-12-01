# A dense set of subdifferentiability points can have probability zero

E. Lipnowski asks whether subdifferentiability holds at most points of the compact effective domain of a proper lower-semicontinuous convex function. The Brøndsted–Rockafellar theorem ensures density in a Banach space. Here is an example in the separable Banach space $\ell^1(\mathbb N)$ where the subdifferentiability set has probability zero under a natural probability measure that gives positive mass to every nonempty relatively open part of the domain. [MathOverflow question by e.lipnowski](https://mathoverflow.net/questions/388805/a-convex-function-is-usually-subdifferentiable) (CC BY-SA 4.0). [A. Brøndsted and R. T. Rockafellar, *On the subdifferentiability of convex functions*](https://sites.math.washington.edu/~rtr/papers/rtr007-Subdifferentiability.pdf).

For $n=0,1,\ldots$ put $d_n=2^{-n}/(n+1)$. Define the box $D=\{x:0\leq x_n\leq d_n\}$ and set

$$
 f(x)=\begin{cases}
    \sum_{n=0}^{\infty}(n+1)x_n,&x\in D,\\
    +\infty,&x\notin D.
 \end{cases}
$$

The map $u\mapsto(d_nu_n)_n$ takes the compact product $[0,1]^{\mathbb N}$ continuously into $\ell^1$, since its coordinate tails are bounded uniformly by $\sum_{n\geq N}d_n$. Its image is $D$. Likewise $\sum_n2^{-n}u_n$ converges uniformly on the product. Each sublevel of $f$ is the image of a closed subset of the compact product and hence is closed. The box is convex, $f$ is affine on it, and $f(0)=0$.

**Exact classification.** Suppose $L$ supports $f$ at $x\in D$. If $x_n>0$, test the supporting inequality at $x-x_ne_n$. Cancelling $x_n$ gives $L(e_n)\geq n+1$. Since $\|e_n\|_1=1$, this forces $n+1\leq\|L\|$ for each occupied coordinate. Thus $x$ has finite support. Conversely, if $x_n=0$ for $n\geq N$, the continuous linear functional $L(y)=\sum_{n<N}(n+1)y_n$ supports $f$ at $x$. On the box every omitted coordinate of $y$ contributes a nonnegative term. Finite truncations converge in $\ell^1$, so these points are dense in $D$.

**Measure.** Let $U_n$ be independent uniform variables on $[0,1]$ and set $X_n=d_nU_n$. Their joint law on $D$ has full support. The inverse image of any open set meeting $D$ contains a nonempty basic cylinder, whose probability is a finite product of positive numbers. For each $n$, $U_n>0$ almost surely. Countable intersection gives $X_n>0$ for every $n$ almost surely. Consequently $f$ is subdifferentiable with probability zero for this law.

**Every probability occurs.** Independently choose a geometrically distributed cutoff $N$ with success probability $1/2$, and truncate $X$ after its first $N$ coordinates. The result is always a point of subdifferentiability. Its law also has full support. Given an open set meeting $D$, a sufficiently long truncation of a point it contains stays in the open set. That same cutoff has positive probability, and by continuity the successful choices of the coordinates form a nonempty open set of positive product probability. Choosing the truncated law with probability $p$ and the original law with probability $1-p$ gives a full-support law for which the probability of subdifferentiability is exactly $p$, for any $0\leq p\leq1$. The supplementary formal proof verifies the whole family.
