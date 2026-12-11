# Competing cubic kernels at total lengths $15q-1$ and $15q+1$

Let $D$ be a three-edge-connected cubic graph on ten vertices other than the Petersen graph. Write

$$F_{D,k}(x)=\sum_{\substack{|S|=k\\D-S\ {\rm connected}}}\ \prod_{e\in S}x_e.$$

For either sign $s=\pm1$, every integer $q\ge1$, and all **nonnegative integer** lengths with $\sum_e x_e=15q+s$, the competitor satisfies

$$F_{D,k}(x)\ \le\ T_k q^k+s\,\frac{kT_k}{15}q^{k-1},\qquad k=0,\ldots,6,$$

where $T=(1,15,105,445,1230,2172,2000)$ are the Petersen counts. The right side is attained on Petersen by $q\mathbf1+s e_i$ for any edge $i$, by edge transitivity and multiaffinity. This comparison concerns the thirteen other eligible kernels. The further question of comparing every integer length vector **on** the Petersen kernel is treated separately. Degrees zero and one are immediate. For degree two all pairs are allowed, and $e_2=((\sum x)^2-\sum x_i^2)/2$ is maximized by the balanced integer vector.

## The cubic coefficient

Relax the actual three-edge cut obstructions by forbidding just the ten triples of edges incident to single vertices. The relaxed polynomial is $F(x)=e_3(x)-\sum_v\prod_{e\ni v}x_e$ and dominates $F_{D,3}$ for $x\ge0$. These allowed triples are the bases of a matroid. To check exchange, take two allowed triples $X,Y$ and $a\in X\setminus Y$. If $Y\setminus X$ is a singleton the exchange gives $Y$. Otherwise the candidate replacements share the two edges in $X\setminus\{a\}$. At most one candidate can be a star since two distinct vertex stars in a simple graph share at most one edge.

The basis-polynomial root $F^{1/3}$ is concave on the nonnegative orthant. Consequently, if $\nabla F(b)\cdot(x-b)\le0$ at $b$ with $F(b)>0$, then $F(x)\le F(b)$. The derivative formula at a boundary point follows by continuity, including $q=1$, $s=-1$. This use of concavity also applies to the rank-$k$ truncations of cographic matroids in the next section. [Brändén and Huh, *Lorentzian polynomials*](https://arxiv.org/abs/1902.03719)

Write $x=q\mathbf1+s z$ for integer $z$ with $\sum z_i=1$. At $\mathbf1$, $F=445$ and all first derivatives equal $89$. The Hessian $H$ has zero diagonal. Off diagonal its entries are $12$ for adjacent edges and $13$ for disjoint edges. It equals $13(J-I)-A$, where $A$ is the adjacency matrix of the line graph. The row sums of $H$ equal $178$. For $b_i=q\mathbf1+s e_i$, multiaffinity gives

$$\nabla F(b_i)=89q^2\mathbf1+s q H e_i,\qquad
\nabla F(b_i)\cdot(x-b_i)=q(Hz)_i.$$

If any $(Hz)_i\le0$, the tangent proves the required bound $F(x)\le445q^3+s89q^2$. Otherwise $y=Hz$ is integral, $y\ge\mathbf1$ and $\sum y_i=178$. For $B=H^{-1}$ the row sums equal $1/178$, so each coordinate satisfies

$$z_j \le 1/178+(178-15)\max_i B_{ji}.$$

The exact rational inversions for the thirteen competitors give an upper bound no larger than $71099496518/43324316959<2$. We conclude $z_j\le1$. If $z$ is a unit vector, equality follows directly. Otherwise $U=\sum z_i^2\ge3$ because $U\equiv\sum z_i\bmod2$.

The Taylor expansion is exact:

$$F(q\mathbf1+s z)-(445q^3+s89q^2)=qQ+sF(z),\qquad Q=\tfrac12 z^T H z.$$

The unsigned vertex-edge incidence matrix satisfies $N^TN=A+2I$, hence $z^TAz\ge-2U$ and $Q\le(13-11U)/2<0$.

**Plus sign.** Nonnegative lengths imply $-q\le z_i\le1$, so $\max_i|z_i|\le q$. Newton's identity and $z_i^3\le z_i^2$ give $6e_3(z)=1-3U+2\sum z_i^3\le1-U$. For a star with entries $a,b,c$, multiply each of $2|ab|\le a^2+b^2$ and its cyclic versions by the remaining absolute entry (at most $q$), then add. Thus $|abc|\le q(a^2+b^2+c^2)/3$. Every edge belongs to two stars. Altogether

$$qQ+F(z)\le q(13-11U)/2+(1-U)/6+2qU/3<0\quad(U\ge3).$$

**Minus sign.** Since $Q<0$, it suffices to treat $q=1$ for this fixed $z$. The integer vector $\mathbf1-z$ is nonnegative, sums to $14$, and differs from the balanced vector of fourteen ones and one zero. Its largest possible $e_3$ is $352$. Indeed, replacing a pair $a>b+1$ by $(a-1,b+1)$ increases $e_3$ weakly by $(a-b-1)$ times the sum of the other entries. Immediately before reaching the balanced vector in such a sequence, the entries must have been $(2,1^{12},0,0)$. This gives $\binom{12}{3}+2\binom{12}{2}=352$. Hence $F(\mathbf1-z)\le352<356=445-89$.

## Degrees four, five and six

Every $F_{D,k}$ is the basis polynomial of a rank-$k$ cographic truncation. For any positive integer vector $a$, put $f=F_{D,k}(a)$ and $g=\nabla F_{D,k}(a)$. Concavity of the $k$-th root and Euler's identity imply

$$F_{D,k}(x)\le (g\cdot x)^k/(k^k f^{k-1}).$$

For each graph and degree, the supplied rational certificate first tests this bound using $g\cdot x\le(15q+s)\max_i g_i$. If it succeeds at $q_0$, it succeeds at every larger $q$. To see this, put $u=1/(15q)$. The variable part of the ratio of the bound to the target is $(1+su)^k/(1+sku)$. Its logarithmic derivative with respect to $u$ is $k(k-1)u/((1+su)(1+sku))\ge0$. The denominator is positive for the entire stated range. All graph/degree/sign combinations certify at $q_0\le5$.

There are 56 uncovered small graph/degree/size/sign cases. Their certificates split the integer simplex into 624 leaf boxes. At a split, a single coordinate is either $\le v$ or $\ge v+1$. The verifier reconstructs both children, tightens the intervals using the total sum, and checks one of three leaf conditions: infeasibility, an exact singleton objective, or an integer tangent bound. The largest $g\cdot x$ in a box is computed by starting at all lower bounds, then allocating the remaining units to coordinates in descending order of $g_i$ up to their capacities. The verifier requires $(\max g\cdot x)^k<(T+1)k^k f^{k-1}$ for the integer target $T$. Since the objective is integral this proves $F_{D,k}\le T$.

## Replay

The degree-six comparison is strict for every competitor except at $q=1$, $s=-1$. The two equality vectors are on kernel `IsP@POUDO` and have a single zero on edge $(6,8)$ or $(7,9)$, with all other lengths one. Contracting either edge gives a graph isomorphic to Petersen with one edge contracted. Thus both exceptions describe the same network up to isomorphism. Run `python strict.py` to replay the stricter leaf certificates and check the two isomorphisms. [Strict verifier](strict.py) · [Its text certificate](strict.json)

Run `python -X utf8 certificate.py` with NetworkX installed and the adjacent `dec11-petersen-density` directory available. The verifier rebuilds each monomial family by removing the selected edges and testing connectivity. It reads the graph list, recomputes which kernels have edge connectivity at least three, verifies every rational inverse bound, and checks the continuum and integer-box certificates with Python integer and rational arithmetic. The optional `--find` mode uses NumPy and SciPy to search for replacement leaf certificates. Floating-point optimization plays no part in the default verification. [Verifier](certificate.py) · [Large-size tangent points](improved.json) · [Finite certificate](finite.json) · [Kernel-list audit](../dec11-petersen-density/kernels.py)
