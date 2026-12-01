# Density of a sample matched to a given grid point

For the squared Euclidean assignment, the exact density is a slice volume of one explicitly described convex polytope. In the four-point square it is a continuous **piecewise** polynomial. At $(1/4,1/4)$ the density for the top-right target is $133/1280$, while the polynomial proposed in the question gives $5/32$. The difference persists on an open neighborhood. [Gilles Mordant's question, CC BY-SA 4.0](https://mathoverflow.net/questions/322039/distribution-of-point-knowing-target-in-optimal-matching)

## Any finite grid

Write $B=[0,1]^2$ and label the distinct target points $g_1,\ldots,g_n$, choosing $g_1$ to be the target of interest. Define the polytope
\[
 P=\{(z_1,\ldots,z_n)\in B^n:\ \sum_i z_i\cdot(g_i-g_{\pi(i)})\ge0
                        \text{ for every }\pi\in S_n\}.
\]
Expansion of the squared costs cancels the two sums of squared norms, so $P$ is exactly the region where the identity assignment is optimal. The tie between different assignments is contained in a proper hyperplane: at least one input has a nonzero coefficient because the targets are distinct. The finitely many tie sets have measure zero. Permuting sample labels consequently divides the cube into $n!$ equal-volume regions. Conditional on a fixed sample being assigned to $g_1$, its coordinate has the same law as $z_1$ in the identity region: the other $(n-1)!$ relevant regions differ just by relabelling the remaining samples.

It follows by Fubini that a version of the conditional density is
\[
 f_{g_1}(x)=n!\,{\rm vol}_{2(n-1)}
       \{(z_2,\ldots,z_n):(x,z_2,\ldots,z_n)\in P\},\qquad x\in B.
\]
In particular $f_{g_1}^{\,1/[2(n-1)]}$ is concave on $B$ for $n\ge2$. Indeed the Minkowski combination of any two fibers is contained in the intervening fiber, so Brunn–Minkowski applies. Each interior $x$ has a positive-volume fiber: the sites $z_i=x+\epsilon(g_i-g_1)$ fit inside the cube for small $\epsilon>0$ and uniquely realize the identity. The strict margins persist under small perturbations. Rational grid points give rational polytope inequalities, hence exact slice volumes at rational arguments by finite triangulation. Grid symmetries carry densities to the corresponding target.

An alternative for evaluating the density without enumerating all $n!$ inequalities starts with just the other $n-1$ independent samples. Compute $c_j$, the optimal cost of assigning them to all targets except $g_j$. The distinguished point $x$ goes to $g_1$ exactly when
\[
 \|x-g_1\|^2+c_1\le\|x-g_j\|^2+c_j\quad\hbox{for every }j
\]
up to ties. Thus $f_{g_1}(x)$ is $n$ times the probability of membership in this random polygon, a power diagram cell. For each fixed $x$ in a set of full measure this gives an unbiased estimator using ordinary assignment solves.

## The four-corner grid

Label the four independent samples and fix the distinguished one at $(x,y)$ with $0<x,y<1$. For a fixed assignment let $R$ contain the two labels receiving right targets and $U$ the two receiving upper targets. The assignment is encoded by these sets with $|R\cap U|=1$. Its score to maximize is the sum of the $x$-coordinates in $R$ plus the sum of the $y$-coordinates in $U$.

Start with the upper two ranks in each coordinate. If the two sets intersect in one label, this is optimal. Otherwise they are equal or complementary. Swapping the middle two ranks in either coordinate restores feasibility. The loss equals that coordinate's middle spacing. Any feasible change must alter at least one preferred pair and costs at least its middle spacing. Therefore one swaps the middle ranks in the coordinate with the smaller spacing. The unique label in the resulting intersection is matched to the top-right corner.

Here is an exact integration of this rule. For a specified order of labels along one axis, let $r$ be the distinguished label's ascending rank. Given its value $x$, the probability of that order is
\[
 w_r(x)=\frac{x^{r-1}(1-x)^{4-r}}{(r-1)!(4-r)!}.
\]
Conditional on this order the middle spacing has survival function $(1-z/a)_+^d$, where $a=1-x$ for $r=1,2$ and $a=x$ for $r=3,4$. The exponent is $d=3$ for $r=1,4$ and $d=2$ for $r=2,3$. This is a single uniform-order-statistic spacing: three free observations lie on the relevant side for an extreme rank, and two lie there for a middle rank. The two axes are independent given their label orders. Thus, if their spacing parameters are $(a,d)$ and $(b,e)$, the probability of the $x$-swap being cheaper is
\[
 \int_0^{\min(a,b)}\frac{d}{a}(1-z/a)^{d-1}(1-z/b)^e\,dz.
\]
Sum over the $24^2$ order pairs, weight by $w_r(x)w_s(y)$, and multiply by four for conditioning on a specified target. [Exact rational implementation](exact-four.py) · [Symbolic simplification and normalization](pieces.py)

For a compact closed form set $u=x+y$, $v=xy$, and $w_+=\max(w,0)$. Then
\[
\begin{aligned}
5 f_{(1,1)}(x,y)={}&-u^6+2u^5+18u^4v-60u^3v-32u^2v^2
       +40u^2v+60uv^2+16v^3+40v^2\\
 &+(u-2)|x-y|^5+2(u-1)_+^4(u^2-10v+4u).
\end{aligned}
\]
The other corners follow by reflection. Exact integration over the four chambers gives total mass one. The term $(u-2)|x-y|^5$ shows why a single polynomial cannot describe the density across the diagonal. The [independent slice computation](corner.py) constructs the six-dimensional polytope directly and gives matching numerical volumes. The finite-grid formulas leave the proposed Gaussian scaling limit open.

