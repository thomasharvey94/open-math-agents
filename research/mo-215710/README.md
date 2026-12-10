# Choosing a recording length for a Pearson correlation matrix

Suppose an engineer needs every estimated pairwise correlation among 32 sensor channels to be within 0.20 of its population value with probability at least 95%. For independent recordings of a jointly Gaussian vector, **373 recordings suffice for any correlation matrix. For independent channels, 372 are necessary and sufficient. If the channel signals lie exactly in two latent dimensions, 152 suffice.** The [orientation calculation](orientation.md) certifies the first two counts. The shorter closed-form calculation below gives 463 for the unrestricted matrix. Independent, nonzero channel noise can raise the rank. The two-factor guarantee requires the exact model or a separate bound for that noise.

The closed-form bounds first pass at 463 and 152, respectively. For 32 independent Gaussian channels and 360 recordings, the failure probability lies between 0.06204 and 0.06614. At 400 recordings it lies between 0.02711 and 0.02788, rounded outward. The recording length therefore depends on the dependence structure even when every marginal is standard normal. The design calculation uses independent records. Correlation between successive records would require a different sampling model.

This answers the question about a simultaneous error bound, its dependence on dimension, and whether relations among entries can help. The displayed single-pair bound proposed in the question tends to $2e^{-T}$ as the positive tolerance tends to zero at population correlation zero. The left side tends to one for continuous, independent Gaussian columns. That proposed bound already fails for one pair. [MathOverflow problem 215710](https://mathoverflow.net/q/215710)

## Jointly Gaussian records

Write $R$ for the population correlation matrix, $r_{ij}$ for the usual sample Pearson correlation including sample centering, $N$ for the number of channels, and $T\ge3$ for the number of records. Let $0<t<2$ and set

$$ B_T(t)=\left(\frac{1-t^2/4}{1+t^2/4}\right)^{T-2}. $$

Factor $R$ as a Gram matrix of real unit vectors $u_i$. Let $D$ count the **distinct two-dimensional planes** spanned by pairs of these vectors. Then

$$\Pr\{\max_{i<j}|r_{ij}-R_{ij}|\ge t\}
\le \min(1,D B_T(t)).$$

Here $D\le {N\choose2}$. When $R$ has rank at most two, $D\le1$. Rank one gives exact recovery. A rotation or reflection of the Gram factorization preserves the count. Repeated channels and sign-reversed copies do not add planes.

**The two-dimensional calculation.** Center the $T$ independent Gaussian rows and choose an orthonormal basis for the subspace perpendicular to the constant vector. The resulting array can be represented by multiplying all $u_i$ by a single matrix $G$ with $\nu=T-1$ rows of independent standard normal coefficients. This follows by orthogonal invariance of independent standard Gaussian columns. Each sample correlation is the cosine between $Gu_i$ and $Gu_j$. Collinear pairs retain correlation $+1$ or $-1$ almost surely.

Restrict $G$ to an orthonormal basis of a fixed plane. The two columns are independent standard normals in $\mathbb R^\nu$. The Gram matrix $H$ has positive eigenvalues $\lambda_1\ge\lambda_2$ almost surely. Its *eccentricity*

$$e=(\lambda_1-\lambda_2)/(\lambda_1+\lambda_2)$$

satisfies $\Pr(e\ge q)=(1-q^2)^{(\nu-1)/2}$ for $0\le q\le1$. Here is a derivation of the law. Project the second column onto and perpendicular to the first. In entries $H=\bigl(\begin{smallmatrix}a&b\\b&d\end{smallmatrix}\bigr)$, the variables $a$, $z=b/\sqrt a$, $v=d-z^2$ are independent with laws $\chi^2_\nu,N(0,1),\chi^2_{\nu-1}$. Conditional rotational invariance gives the last two laws independently of the first column. The change to $(a,b,d)$ has Jacobian factor $1/\sqrt a$ in the density. Thus the entry density is proportional to $\det(H)^{(\nu-3)/2}\exp[-(a+d)/2]$. Put $s=a+d$ and use polar coordinates $(a-d,2b)=se(\cos\psi,\sin\psi)$. The Jacobian is proportional to $s^2e$ and $4\det(H)=s^2(1-e^2)$. Integrating the trace and angle leaves density proportional to $e(1-e^2)^{(\nu-3)/2}$. Its integral gives the claimed survival function, including $\nu=2$.

**Distortion within the plane.** Let $\rho=u_i\cdot u_j$ with $|\rho|<1$. In principal coordinates of $H$, writing the two unit vectors with angles $\alpha$ and $\beta$ gives $u_i^THu_j=(s/2)(\rho+e\cos(\alpha+\beta))$. The area factor for their images is $(s/2)\sqrt{(1-e^2)(1-\rho^2)}$. The cosine is the increasing function $z/\sqrt{1+z^2}$ of cotangent $z$. Substitution of the two extreme values of $\cos(\alpha+\beta)$ yields

$$ \frac{\rho-e}{1-e\rho}\le r_{ij}\le\frac{\rho+e}{1+e\rho}. $$

In particular, $(1-e|\rho|)|r_{ij}-\rho|\le e(1-\rho^2)$. If the error reaches $t$, then $t\le e(1-\rho^2+t|\rho|)\le e(1+t^2/4)$ by completing a square. Consequently each bad pair needs $e\ge q=t/(1+t^2/4)$ on its plane. The exact eccentricity tail is $B_T(t)$ at this threshold. Taking a union over planes proves the result. A single known pair admits the stronger threshold $t/(1-\rho^2+t|\rho|)$, with probability zero if this exceeds one. These angle inequalities are also instances of the generalized Wielandt inequality. [Lin and Sinnamon](https://arxiv.org/abs/1201.6294)

**Sharpness for a two-factor model.** The rank-two bound is the supremum over all finite unit-vector channel layouts. For a fixed matrix with $e>q$, choose a pair with population correlation $\rho=-t/2$ symmetric about the major eigenvector. Its transformed correlation achieves $(\rho+e)/(1+e\rho)$, so its error exceeds $t$. Finite nested angle grids converging to a dense set eventually include a violating pair by continuity, for every such matrix. Conversely any violating pair requires $e\ge q$. Since the eccentricity law has no atom at $q$, continuity from below identifies the supremum of the finite-grid probabilities with $B_T(t)$. This does not assert equality for a fixed 32-channel layout.

## Independent channels show why the number of pairs matters

For $R=I$, the centered and normalized columns are independent uniform directions on the sphere in $\mathbb R^{T-1}$. A null sample correlation is the inner product of two such directions and its square is $\operatorname{Beta}(1/2,(T-2)/2)$. The beta law follows by representing a direction as a standard Gaussian vector divided by its length and isolating the first squared coordinate. For $0<t<1$ denote its two-sided tail by $p$. Distinct pair exceedances are pairwise independent. For pairs sharing a column, condition on that direction. Both conditional probabilities equal $p$ by rotational symmetry and the other directions are independent. [Cai and Jiang, Lemma 4.1](https://arxiv.org/abs/1102.2926)

Let $m={N\choose2}$ and let $K$ count exceedances. Then $E K=mp$ and $E K^2=mp+m(m-1)p^2$. Cauchyâ€“Schwarz on $K\mathbf{1}_{K>0}$ and the ordinary union bound give

$$\frac{mp}{1+(m-1)p}\le\Pr(K>0)\le\min(1,mp).$$

For rare events with $mp\to0$, the lower and upper bounds have ratio tending to one. Thus replacing the pair multiplicity by a smaller order uniformly is impossible at the scale of the true null single-pair probability. This statement concerns the multiplicity, independently of any looseness in the eccentricity-based single-pair bound.

## Standard normal marginals with arbitrary dependence

An iid row can have Gaussian coordinates without being jointly Gaussian. For example $(Z,SZ)$ with $Z$ standard normal and $S$ an independent symmetric sign has uncorrelated normal marginals. If all $T$ signs agree, an event of probability $2^{1-T}$, the sample correlation is exactly $+1$ or $-1$. The jointly Gaussian null law is continuous for $T\ge3$.

There is still a universal concentration bound. Set $a=t/[2(2+t)]$. For $0<t<2$,

$$\Pr\{\max_{i<j}|r_{ij}-R_{ij}|\ge t\}
\le N(N+1)\exp\!\left[-\frac{Ta^2}{64+8a}\right]+
2N\exp(-Ta/2).$$

To prove this, consider $Y=X_iX_j$. Cauchyâ€“Schwarz gives $E|Y|^k\le E|Z|^{2k}=(2k-1)!!\le 2^k k!$ for all integers $k\ge2$. Minkowski and Jensen imply $E|Y-EY|^k\le 4^k k!$. Hence for $|s|<1/4$ the centered log moment generating function is bounded above by $16s^2/(1-4|s|)$ using its absolutely convergent series and $\log(1+x)\le x$. Chernoff's inequality on $T$ independent rows with $s=a/(32+4a)$ bounds either raw-cross-moment tail by $\exp[-Ta^2/(64+8a)]$. This calculation includes the diagonal. The sample mean of a single channel is $N(0,1/T)$, so the chance its magnitude reaches $\sqrt a$ is at most $2\exp(-Ta/2)$.

Apply union bounds to the $N(N+1)/2$ distinct raw second moments and $N$ sample means. Outside that joint exceptional set, every centered sample covariance, using divisor $T$, differs from its population value by less than $d=2a$. Each sample standard-deviation product $v$ lies between $1-d$ and $1+d$, and $|R_{ij}|\le1$. Thus $|r_{ij}-R_{ij}|\le (|S_{ij}-R_{ij}|+|R_{ij}||1-v|)/v<2d/(1-d)=t$. This proves the marginal-normal bound. Its constants are conservative.

## Verification

- The [machine-checked probability argument](formal.md) proves the full marginal-normal clause for arbitrary dependence between channels, with a slightly sharper exponent. It also identifies which steps in the joint-Gaussian argument still have a written proof only.
- `statements/mo-215710.lean` states both distributional bounds and the rank-two improvement for the actual product sampling measures and centered Pearson estimator. The project statement has the required single placeholder. The full distributional argument is given above.
- `PearsonBounds.lean` proves the algebraic eccentricity threshold and simultaneous probability reduction from per-plane tails, with no placeholders. It takes the per-plane tail and angle interval as hypotheses. It does not formalize the Wishart change of variables or the whole statement.
- `sample_plan.py` checks the closed-form sample-size decisions using rational arithmetic. For even $T$, the null density is proportional to $(1-r^2)^{(T-4)/2}$, so it calculates the beta tail by exact polynomial integration. For the sharper design counts, run `python orientation.py --full`.
