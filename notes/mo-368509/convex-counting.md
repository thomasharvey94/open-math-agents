# Counting lattice points with convex constraints in dimension two

The running time depends on how a convex constraint is supplied. With a succinct, polynomial-time separation procedure, exact counting is already #P-hard for integral polygons in the plane. For an explicitly listed rational polytope, Barvinok's fixed-dimensional algorithm runs in polynomial time in the size of that list. Even a two-dimensional region given by a fixed number of explicit quadratic constraints has a published factoring lower bound. The source question is by VS., CC BY-SA 4.0. [MathOverflow question](https://mathoverflow.net/questions/368509) · [License](https://creativecommons.org/licenses/by-sa/4.0/) · [Barvinok, 1994](https://doi.org/10.1287/moor.19.4.769)

## A succinct integral polygon

Given a Boolean formula $F$ on $k$ indexed variables, let $N=2^k$. Each $t$ in $0,\ldots,N-1$ encodes an assignment by its $k$ binary digits, least significant first. Let $b_t\in\{0,1\}$ be its truth value and set $b_N=0$. Define

$$h_t=t^2+b_t,\qquad H=N^2+1.$$

Join $(t,h_t)$ to $(t+1,h_{t+1})$ linearly for $0\le t<N$. Take the closed region above this linearly interpolated function, below $y=H$, and between $x=0$ and $x=N$. It is convex because the consecutive slope differences are

$$h_{t+2}-2h_{t+1}+h_t=2+b_{t+2}-2b_{t+1}+b_t\ge0.$$

All endpoints of the lower and upper boundaries have integer coordinates. The finite input consists of $k$ and the formula, with the $k$ variables explicitly indexed. The usual #SAT input convention allows $k$ to be bounded by the formula length. No list of $2^k$ facets is part of this representation.

## Exact separation and bit complexity

For a rational query $(x,y)$, first check the four box inequalities $0\le x\le N$ and $0\le y\le H$. If they all hold, let $t=\min(\lfloor x\rfloor,N-1)$. Evaluate $F$ at the binary representations of $t$ and $t+1$ (using the fixed endpoint value if $t+1=N$). Write $d=h_{t+1}-h_t$. In this interval, all the lower-bound inequalities reduce to the single test

$$y\ge dx+(h_t-dt).$$

If the test fails, the half-space $dX-Y\le dt-h_t$ contains the entire polygon and strictly excludes the query. The box tests also return separating coordinate half-spaces. Hence the input provides an exact separation algorithm on every rational point. It uses two formula evaluations, integer division to find the floor, and a fixed number of arithmetic operations on numbers of $O(k+L)$ bits, where $L$ is the query's binary length. The separating normal and offset have $O(k)$ bits.

## The count

At integer abscissa $t$, the permitted integer ordinates are exactly $h_t,h_t+1,\ldots,H$. Replacing all truth values by zero gives a baseline of

$$B=(N+1)(H+1)-\frac{N(N+1)(2N+1)}{6}.$$

Exactly one lattice point $(t,t^2)$ disappears for each satisfying assignment. Thus the number of satisfying assignments is $B-\#(K_F\cap\mathbb Z^2)$. This is a reduction with one exact count and polynomial-time integer postprocessing. The baseline has $O(k)$ bits. In particular, a uniform polynomial-time exact counting algorithm for these succinct polygon inputs would give one for #SAT. [Valiant, *The Complexity of Enumeration and Reliability Problems*](https://doi.org/10.1137/0208032)

For example, $(z_0\lor z_1)\land(\neg z_0\lor z_2)$ gives a baseline of 390 and a lifted polygon with 386 lattice points, yielding its four satisfying assignments. The executable check also tests every two-variable truth table and verifies rational separation certificates against every polygon vertex. [Exact separation and checks](separation.py)

If the separator is available only through queries, the same family gives an unconditional deterministic query lower bound. Run an exact counting algorithm on the all-zero truth table with the separator defined above. Each call consults at most two of the $N$ bits. After fewer than $\lceil N/2\rceil$ calls at least one bit is untouched. Setting just that bit to one preserves every answer in the adaptive transcript and reduces the count by one. Both inputs have short descriptions: a single conjunction of $k$ literals specifies the changed assignment. Thus a deterministic algorithm restricted to this oracle requires at least $\lceil N/2\rceil$ calls in the worst case. The preceding #SAT reduction also covers algorithms that can inspect the formula itself.

For the explicit nonlinear setting, Khachiyan and Porkolab give a different obstruction. If $C(a,b)$ counts integer points with $1\le x\le a$, $1\le y\le b$, and $xy\ge b$, then $C(a,b)-C(a,b+1)+a$ counts the divisors of $b$ in $[1,a]$. Binary search with this count finds the smallest nontrivial divisor, if one exists. This is a polynomial-time reduction from factoring to a two-dimensional convex semialgebraic counting problem. [Khachiyan and Porkolab, *Integer Optimization on Convex Semialgebraic Sets*, p. 210](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Khachiyan/00230207.pdf#page=4)

The Lean proof verifies convexity, the interval-local membership criterion, the correspondence with integer lattice points, the closed-form baseline, and the exact reduction for Boolean formulas of every size. [Statement](statements/mo-368509.lean) · [Proof](proofs/mo-368509.lean)
