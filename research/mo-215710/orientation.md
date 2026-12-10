# A 32-channel recording budget with a uniform error guarantee

For 32 channels, target an absolute error at most 0.20 in every correlation with probability at least 95%. Under independent recordings of a standardized jointly Gaussian vector, **373 records suffice for every population correlation matrix**. Under independent Gaussian channels **372 records are necessary and sufficient** for this design, among record counts of at least three. The first result uses numerical bounds with outward integer rounding. The second uses the exact null marginal law and the dependence between correlations sharing channels. Both use ordinary Pearson correlations with sample centering.

## Uniform certification over all correlations

Use the two-column Wishart representation and the eccentricity distribution derived in the [main analysis](README.md). Conditional on its eccentricity \(e\), the direction of the traceless part of the Gram matrix is uniform on the circle. This follows directly from its density in polar coordinates, which is independent of angle. The scalar \(c=\cos\phi\) with \(\phi\) uniform on \([0,\pi]\) therefore suffices for any fixed pair. If its population correlation is \(r\), its observed correlation is distributed as

\[
 V(r,e,c)=\frac{r+ec}{\sqrt{(r+ec)^2+(1-r^2)(1-e^2)}} .
\]

Pairs with \(|r|=1\) have zero error almost surely. For \(|r|<1\), \(e<1\), differentiation shows that \(V\) is increasing in \(r\) (the derivative has sign \(1+rec>0\)) and is nondecreasing in \(c\). Use the symmetry \(V(-r,e,-c)=-V(r,e,c)\). For all \(r\) in a bin \([l,h]\), an upper bound on the upper-tail probability is obtained by testing \(V(h,e,c)\ge l+0.20\). Reflect the interval for the lower tail. The code joins the two tails on each bin before taking the supremum over bins.

For a fixed endpoint \(r\), cutoff \(s>r\) and upper bound \(c\) on one angular cell, the upper-tail condition is equivalent, for \(-1<s<1\), to

\[
 F(e)=\frac{r+ce}{\sqrt{1-e^2}}\ \ge\ s\sqrt{\frac{1-r^2}{1-s^2}}.
\]

Bound \(F\) on the entire radial prefix \([0,v]\). Its derivative has the sign of \(c+re\), so the maximum is attained at an endpoint or at the interior maximum \(e=-c/r\) when \(r<0<c\). At that stationary point \(F=-\sqrt{r^2-c^2}\). A sign-aware integer comparison can check that all maxima are strictly below the cutoff. A binary search produces a safe radius \(v\), rounded down. The event in this angle cell then has conditional probability at most \((1-v^2)^{(T-2)/2}\). Summing over equal angular cells retains their probabilities. Applying an ordinary union bound over the 496 channel pairs gives the matrix failure bound; pairs may be dependent.

The angular grid uses repeated half-angle square roots with integer outward rounding. The population-correlation partition is refined until the entire bin passes the exact \(1/20\) test. Coverage of \([0,1]\) is checked and the reflection argument covers negative correlations. At 373 records, 1,651 intervals certify probability at most 0.05 using exact integer comparisons. At 374 records, 390 intervals suffice and the largest certified matrix failure bound rounds upward to **0.049997**. Different maximizing-bin bounds reflect the adaptive stopping rule. The near-threshold figure is a certificate and need not approximate the true worst-case probability closely.

## Exact independent-channel design

With independent channels, the centered standardized columns are iid directions on the sphere. Their pairwise inner products give the sample correlations. Write \(p\) for the probability one pair exceeds the tolerance in absolute value. Exceedances along any forest of distinct channel pairs are independent: condition on all directions except a leaf; the remaining edge has conditional probability \(p\) regardless of its neighbour's direction, and the leaf can be removed successively. With three distinct edges the only nonforest case is a triangle, whose intersection has probability at most \(p^2\) by dropping one edge. Let \(m=496\), \(d=\binom{32}3\). The second and third inclusion-exclusion sums imply

\[
 mp-\binom m2p^2\ \le\ P(\text{any failure})\ \le\
 mp-\binom m2p^2+[\binom m3-d]p^3+d p^2 .
\]

For 372 records the density of an individual correlation is proportional to \((1-x^2)^{184}\). Exact rational integration gives a matrix failure upper bound of **0.0497855**, rounded up. At 371 records the density has exponent \(183.5\). Direct monotone rectangle integration on \([0,1]\) and \([0.2,1]\), with integer square-root enclosures at the endpoints, gives a matrix failure lower bound of **0.0506364**, rounded down.

For completeness, the pair tail \(p\) increases as records are removed: the squared inner product is the first squared normal coordinate divided by the sum of \(T-1\) squared iid normal coordinates, which can be coupled across dimensions. The second-order lower bound increases in \(p\) as long as \(p\le 1/m\). For \(p\ge1/m\), pairwise independence and the second moment of the number of failing pairs give the lower bound \(mp/[1+(m-1)p]>1/2\). Thus every smaller admissible independent-channel design also fails the 5% specification.

Run `python orientation.py` for the quick 374-record and independent-channel checks. Add `--full` for the finer 373-record certificate. The replay uses only the Python standard library and `sample_plan.py`. The Wishart change of variables is analytical. The script exhaustively encloses the resulting radial and angular expressions.
