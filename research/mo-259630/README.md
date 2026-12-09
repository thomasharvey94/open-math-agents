# Certified initial slopes for two steady heat-flow branches

Holmes and Spence studied the boundary problem $y''=y^2-x$, $y(0)=0$, $y(x)/\sqrt{x}\to1$. It arises in an asymptotic model of an internally heated fluid in a vertical channel. The MathOverflow question asks for the initial slopes to $10^{-16}$ or better. Each interval below has **width $10^{-80}$**. A solver can use these to initialize either mathematical branch. [Original question](https://mathoverflow.net/questions/259630/solving-a-boundary-value-problem-numerically-with-high-precision) · [Holmes and Spence, 1984](https://doi.org/10.1093/qjmam/37.4.525) · [Hastings and Troy, 1989](https://doi.org/10.1137/0520045)

| Branch | Certified slope interval, given as center ± radius |
|---|---|
| Positive initial slope | `0.924375487437565118381417289812912467018695890072440146317332845475384912777567758` ± $5\times10^{-81}$ |
| Negative initial slope | `−3.791990599457878350559386566582613036575160724937856036269621120992824767661375914` ± $5\times10^{-81}$ |

The earlier project note by **@SirMacke** reported two mutually consistent numerical estimates to about 32 decimal places and correctly identified Taylor shooting as a practical method. The short check uses those estimates as guesses. The extended calculation starts from six-decimal guesses, refines them and certifies the results with two separate implementations. The proof of accuracy below establishes existence inside each reported interval without placing a boundary condition at a finite substitute for infinity. The earlier analysis of the branch count belongs to the cited authors. [Project discussion, note 2036476](https://lefttosolve.com/p/mo-259630)

## Why two finite exits certify an infinite-domain solution

1. Take an interval of trial slopes. Validated integration shows that **every** slope in it reaches $x=8$ with $|y(8)-\sqrt{8}|<1$. Subsequent integration checks each endpoint separately. One endpoint exits through $y=\sqrt{x}+1$ before touching the lower face and the other exits through $y=\sqrt{x}-1$ before touching the upper face.
2. Put $u=y-\sqrt{x}$. At the upper face $u''=2\sqrt{x}+1+1/(4x^{3/2})>0$. At the lower face $u''=-2\sqrt{x}+1+1/(4x^{3/2})<0$ for $x\ge8$. A first upper hit from the interior therefore has strictly positive derivative. A horizontal tangent would be a strict local minimum, contradicting the preceding interior points. The lower hit has strictly negative derivative by the same reasoning.
3. Slopes whose first exit is through either face form two disjoint relatively open sets. To see openness, continue slightly past a transverse hit. The trajectory stays a positive distance from the opposite face on the compact interval up to that time. Continuous dependence of a smooth ODE on its initial slope preserves these two facts for nearby slopes.
4. Both open sets are nonempty and cannot cover a connected interval. For an uncovered slope the solution stays in the strip. It cannot terminate at a finite $x$ there. On any such finite interval $y$ is bounded by the strip, hence $y''=y^2-x$ and then $y'$ are bounded, and the smooth initial-value problem can be continued. Dividing the strip bound by $\sqrt{x}$ gives the required limit.

For the positive bracket, the left endpoint exits below and the right endpoint above by $x=59.5$. For the negative bracket the exits occur in reverse order by $x=60.25$. This argument does not require all intermediate trajectories to be ordered by their initial slopes, a property that would be particularly delicate on the negative branch.

## How the integer certificate works

About a point $x_0$, write $y(x_0+h)=\sum_{k\ge0}c_k h^k$. The recurrence begins with $c_0=y(x_0)$, $c_1=y'(x_0)$ and

$$
c_{k+2}=\frac{\sum_{i=0}^k c_i c_{k-i}-x_0\,1_{k=0}-1_{k=1}}{(k+1)(k+2)}.
$$

On each step the checker verifies $|c_k|\le16\,2^k$ for $k=0,1,2,3$. Induction extends the bound to all $k$, since for $k\ge2$ the convolution contains $k+1$ terms of size at most $16^2 2^k$ and $4\le k+2$. The resulting series and its first two derivatives converge inside radius $1/2$. The recurrence makes its sum solve the differential equation there, and local uniqueness identifies the solution. With step $1/8$, all discarded coefficients are bounded by a geometric tail of ratio $1/4$. Differentiating its scalar majorant bounds the derivative tail as well.

The checker encloses the endpoint state, the derivative and the trajectory over the **whole step**. It thereby rules out an opposite-face hit between mesh points. All endpoints use integers on a fixed binary grid, division rounds outwards, and integer square roots enclose the moving boundaries. The short replay uses 280 fractional bits and degree 112. The extended replay uses 760 fractional bits and degree 288. These are reproducible numerical certificates with a mathematical proof of the shooting implication. The separate Lean files specify exactly which analytic steps were kernel-checked.

## Reproducing or refining the result

From this directory, run

```sh
python benchmark/integer_check.py
python benchmark/integer_check.py --extended
```

Both work offline with standard Python. The short run checks brackets of width $10^{-27}$, already narrower than the source request. The extended run checks the displayed $10^{-80}$ widths without regenerating candidate slopes. Install `python-flint` to use the separate real-ball checker or to compute new candidate brackets.

```sh
python benchmark/certify.py
python benchmark/refine.py --places 40
python benchmark/refine.py --places 80
```

The proposal stage uses an asymptotic boundary prediction and Newton shooting on increasingly long intervals. It starts at `0.924376` and `−3.79199`. Those predictions carry no evidential weight until the two-exit replay passes. For a rescaled model $Y''=A Y^2-Bx$ with $A,B>0$ and matching far-field behavior, use $Y(x)=A^{-3/5}B^{2/5}y((AB)^{1/5}x)$. The physical initial gradient scales by $A^{-2/5}B^{3/5}$, so the same normalized brackets apply.

The [Lean statement and shooting lemmas](formal/README.md) give the precise scope of the formal checks and instructions for replaying them.
