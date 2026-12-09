# Computing a fluid moment across the hypergeometric branch cut

A kinematic fluid calculation needs the integral below. Directly summing the usual infinite series for its hypergeometric factor generally diverges. We reduce the full moment to a finite recurrence. The implementation returns rigorous intervals for its real and imaginary parts, or evaluates the hypergeometric factor itself. We take the moment indices $m,\ell$ to be nonnegative integers, $\epsilon>0$ and $\alpha\ge0$. The source gives no measured parameters, so the numerical examples test the calculation. [Original question and Henri Cohen’s answer](https://mathoverflow.net/questions/282060/efficient-numeric-routines-for-computing-2f-0)

$$
I=\int_0^\alpha t^m\,{}_2F_0\left(-p,m+2; (t-1)/\epsilon\right)\,dt,\qquad p=\ell+\tfrac12.
$$

## A reduction specific to the full moment

For $X$ with gamma shape $m+2$ and unit rate, the Borel-summed special function equals $\mathbb E[(1-zX)^p]$. Swapping the two hypergeometric parameters places the positive integer in the gamma density. For $z>0$, the upper and lower limits in the **z plane** are conjugates. In the upper limit a negative base contributes $(-1)^{\ell+1}i$ times its absolute value to the power $p$. Cohen suggests Tricomi's function and exponential quadrature. Johansson gives rigorous general-purpose algorithms. The reduction here uses the particular match between the fluid moment index and the gamma shape. [Johansson, Computing hypergeometric functions rigorously](https://fredrikj.net/math/hypgeom.pdf) · [NIST integral representations](https://dlmf.nist.gov/13.4)

Substitute $t=\alpha v$. With $v$ independent of $X$ and beta-distributed with parameters $(m+1,1)$, set $Y=vX$ and $S=(1-v)X$. Their joint density factors as $y^m e^{-y}e^{-s}/m!$ on the positive quadrant. Indeed $x=y+s$, $v=y/(y+s)$, with absolute inverse Jacobian $1/(y+s)$. Thus $Y$ has gamma shape $m+1$ and $S$ is exponential, independently. Writing $W=S+(1-\alpha)Y$ gives

$$
I=\frac{\alpha^{m+1}}{m+1}\;\mathbb E[(1+W/\epsilon)^p].
$$

At $\alpha=1$ the whole dependence on $m$ is a divisor $m+1$. Write $K(c)=\int_0^\infty e^{-w}(1+w/c)^p\,dw$. Then $I=K(\epsilon)/(m+1)$.

For $0<\alpha<1$, put $k=1-\alpha$. The scaled density $\alpha^{m+1}f_W(w)$ vanishes for $w<0$. For $w\ge0$ it is $e^{-w}P(m+1,\alpha w/k)$, where $P$ is the regularized lower incomplete gamma function. This follows by integrating $e^{-w}e^{-\alpha y}y^m/m!$ from zero to $w/k$. Expanding the finite integer-shape gamma tail gives

$$
(m+1)I=K(\epsilon)-k\sum_{j=0}^m\frac{\alpha^j}{j!}
\int_0^\infty e^{-s}s^j(1+s/c)^p\,ds,\qquad c=\epsilon/k.
$$

For $\alpha>1$ put $h=\alpha-1$ and $c=\epsilon/h$. The scaled density on $w\ge0$ is exactly $e^{-w}$. On $w=-hs<0$ it is $e^{-s}\sum_{j=0}^m(\alpha s)^j/j!$. Consequently

$$
(m+1)I=K(\epsilon)+h\sum_{j=0}^m\frac{\alpha^j}{j!}
\int_0^\infty e^{-s}s^j(1-s/c)^p\,ds.
$$

The cut integral splits at $s=c$ into a positive real part and a separate positive tail multiplied by the chosen phase. This keeps an exponentially small imaginary component visible even when a double-precision calculation would round it to zero.

## Finite recurrence and certified precision

For the positive kernel the zeroth moment at exponent $-1/2$ is $\sqrt{\pi c}\,e^c\operatorname{erfc}(\sqrt c)$. Raising the exponent by one uses $K_p=1+(p/c)K_{p-1}$. For the cut kernel the finite positive part begins at $\sqrt{\pi c}\,e^{-c}\operatorname{erfi}(\sqrt c)$ and uses $R_p=1-(p/c)R_{p-1}$. The far tail has zeroth magnitude $e^{-c}c^{-p}\Gamma(p+1)$.

Write $J_j$ for the $j$th exponentially weighted moment of one of the kernels. For $j\ge1$ integration by parts gives

$$
J_{j+1}=(j+p+1-c)J_j+jcJ_{j-1}\quad\text{(positive kernel)},
$$
$$
J_{j+1}=(j+p+1+c)J_j-jcJ_{j-1}\quad\text{(cut kernel, each part)}.
$$

At $j=0$ the boundary term adds $c$ in the first recurrence, subtracts $c$ for the finite cut component and is zero for the tail. These formulas also evaluate the original special function directly using $j=m+1$, dividing by $(m+1)!$ and setting $c=1/|z|$. At $z=0$ the value is one. For small negative $z$, Taylor's theorem inside the gamma expectation bounds the error by the magnitude of the first omitted term once its index exceeds $p$. The direct evaluator tries this lower-cost option before the recurrence.

Some parameter combinations produce strong cancellation. Arb ball arithmetic tracks the accumulated error, increasing precision until **each nonzero component** separately achieves its requested relative accuracy. Exhausting the precision budget reports failure.

| $m,\ell$ | $\epsilon$ | $\alpha$ | Real part | Imaginary part, upper limit | Working bits for 90-bit accuracy |
|---|---:|---:|---:|---:|---:|
| 0, 0 | 1 | 1 | 1.3789360780707 | 0 | 122 |
| 4, 2 | 0.25 | 0.9 | 26.580279283227 | 0 | 122 |
| 2, 1 | 0.1 | 1.2 | 15.486156290507 | 1.95820680857 | 122 |
| 7, 0 | 3 | 2 | 1.2036508408120 | −34.0031231701 | 122 |
| 12, 3 | 1,000 | 1.001 | 0.078198979137948 | 6.2330 × 10⁻⁴³⁴²⁵⁶ | 488 |
| 48, 8 | 10 | 0.001 | 1.2839326121 × 10⁻¹⁴² | 0 | 976 |

## When the choice of branch matters

Consider the magnitude of the omitted imaginary component divided by the real part. For $t>1$, the real part of the pointwise kernel decreases with $t$, while the magnitude of the imaginary part strictly increases. This follows inside the gamma expectation from the positive-part powers of $1-(t-1)X/\epsilon$ and its negative. The instantaneous ratio is strictly increasing for $t>1$. The integrated ratio is its average with positive weight $t^m\operatorname{Re}({}_2F_0)$, and therefore also strictly increases after one. It eventually exceeds every fixed positive threshold. In fact, the real integrand of the full moment is $O(t^{-2})$ at large $t$ by restricting $X$ to $[0,\epsilon/(t-1)]$. The imaginary integrand grows on the fixed interval $1<X<2$.

For $m=2$, $\ell=1$ and $\epsilon=0.1$, dropping the imaginary part first exceeds **1% of the real part at $\alpha\simeq1.0893206415$**. With $\epsilon=1$ the cutoff is 1.2514764805. Each bisection decision uses an interval inequality and the script prints exact rational endpoints. This quantifies sensitivity to a continuation convention. Selecting the physically intended convention requires information from the fluid model.

## Replay

Install Python, `python-flint` and `mpmath`. From this directory run

```sh
python benchmark/moments.py 2 1 1/10 6/5 --bits 90
python benchmark/check.py
python benchmark/branch_threshold.py
```

The first command prints rigorous enclosures. The second compares ten full moments against a separate Arb calculation using Tricomi, Kummer and incomplete gamma functions. Four cases also use high-precision quadrature of the **original outer integrand**. Fifteen direct special-function values are compared with mpmath over both argument signs. The third command reproduces nine branch thresholds and their bracket widths. [Formal results and Lean replay](formal/README.md)
