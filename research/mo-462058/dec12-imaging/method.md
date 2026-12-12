# Reconstructing an image from corner returns

For an image $f(x,y)\in\{0,1\}$ on the nonnegative integer grid, let
$H_f(k)$ count the readings on all ordered walks of length $2k$ from the
origin back to the origin. Each reading sums $f$ over all visited vertices,
with multiplicities. Let $M_f(k)$ and $S_f(k)$ be the sum and sum of squares
of these readings. The radius of $(x,y)$ is $x+y$. No such walk reaches a
site of radius greater than $k$.

[The proposed reduction](reductions/mo-462058.R1.H2.R1.lean) targets the
[existing finite observation question](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-462058.R1.lean).
It uses compactness of the product of finite pixel spaces. At fixed radius
the pairs of images with given local failures of equality and reflection
form a compact set. Distinguishability at any fixed length is an open
condition because only finitely many pixels are involved. If every such
pair is distinguishable then a finite subcover gives a uniform length.
The reduction splits the remaining work into reflected counts and their
orientations. It supplies no universal explicit length.

## Recovering reflected counts

On shell $n$, let $d_i$ be the difference in counts of marked pixels between
$g$ and $f$ at the orbit of $(i,n-i)$, for $0\le i\le n/2$. A diagonal
pixel counts once. Thus $|d_i|\le 2$ and $|d_{n/2}|\le 1$ when $n$ is even.
Assume reflected counts agree strictly inside this shell. Write $e_i$
for the corresponding differences on shell $n+1$, and $b_{ni}={n\choose i}$.

A distinguished visit to a site cuts a return into two independent walks.
Reversing the second walk gives two paths from the corner. At length $2n$
a site on shell $n$ permits exactly two shortest pieces. At length $2n+2$
either one of these pieces has two extra steps, or the visited site lies
on shell $n+1$ and both pieces are shortest. Contributions of the inner
orbits cancel by reflection. Consequently

$$
M_g(n)-M_f(n) = \sum_i b_{ni}^2 d_i,
$$
$$
M_g(n+1)-M_f(n+1) = 2\sum_i b_{ni} K_{ni} d_i
                      + \sum_i b_{n+1,i}^2 e_i .
$$

Here $K_{ni}$ counts paths with two extra steps to $(i,n-i)$. With $y=n-i$,

$$
K_{ni}=(i+1){n+2\choose i+2}+(y+1){n+2\choose y+2}.
$$

In the first term exactly one horizontal step goes left. Of the $i+2$
positions for this step among the horizontal steps, only the first is
forbidden. All vertical steps go up. The second term interchanges the axes.
The [formal identities](PairFormula.lean) use the equivalent [one-step
recurrence](Delay.lean). For the second identity, [Transfer.lean](Transfer.lean)
proves that lattice adjacency is self-adjoint under finite sums with vanishing
boundary terms. [Leak.lean](Leak.lean) moves the adjacency operator from the
first moment to the path count one step at a time. Only the source terms at
times $n,n+1,n+2$ survive.

### Lean certificate

[Decoder.lean](Decoder.lean) checks the first equation from the central
coefficient outward. At a node with $k$ digits left, an absolute residual
larger than twice the sum of the first $k$ weights is impossible. Each
surviving node checks all five digits, even at a diagonal. This overestimate
preserves soundness. [TwinCheck.lean](TwinCheck.lean) also records the residual
from the second equation. At a nonzero leaf of the first equation it verifies
that the next shell cannot cancel that residual. [Horizon.lean](Horizon.lean)
uses these checks for every shell through 34, using the second equation only
at 14 and 33. The finite decisions reduce in Lean's kernel.

[Fourteen.lean](Fourteen.lean) and [TwoRead.lean](TwoRead.lean) prove the
sharp change at radius 14 using the masks $\{(6,8)\}$ and
$\{(4,10),(5,9),(9,5)\}$. Their total difference at length 30 is 45,753,708
by direct arithmetic. At length 28 each walk can visit shell 14 only at
its midpoint. All other sites are unmarked. Thus the reading is 0 or 1
and equality of totals also gives equality of the full histograms then.
At every shorter length all readings are zero.

The [outer wedge result](Wedge.lean) is independent of the finite bound.
For $3(i+1)\le n$, $b_{n,i+1}^2\ge 4b_{ni}^2$. Each new weight in this
range exceeds twice the combined earlier weights. If the central band is
already known, the last differing outer digit cannot be cancelled. This
works at every radius.

### Independent integer search

[shell_search.py](shell_search.py) solves exact signed equations by grouping
successive weights into blocks. The modulus after a block is the greatest
common divisor of the remaining weights. A partial sum must equal the target
modulo that divisor. The final block tests integer equality. Each block is
split into two halves and joined by residue, retaining all matches. A cap
raises an exception before any incomplete result is reported. The script
checks its search against exhaustive enumeration through shell 11 and its
detour counts against walk histograms through shell 9.

[The report](shell-219.json) tests every first differing shell from 0 to 219.
The sole possibilities up to sign in the first equation are shown below.
Digits on omitted orbits are zero. None has a solution of the second
equation with total difference zero, even allowing arbitrary new digits.

| Shell | Nonzero digits in order | Starting index | Number of extensions |
|---:|---|---:|---:|
| 14 | 1, 2, −1 | 4 | 0 |
| 33 | 2, −2, −1, 1 | 12 | 0 |
| 62 | 1, 1, −1 | 26 | 0 |
| 62 | 2, 2, −2 | 26 | 0 |

Therefore the totals through length 438 determine the folded profile
through radius 219. The largest shell requiring the second equation is 62.
The independent search does not establish the assertion for all radii.

[recover.py](recover.py) subtracts the previously recovered inner
contributions and enumerates nonnegative orbit counts in each new layer.
The number of length $n+2j$ paths to $(i,n-i)$ is

$$
\left[{n+2j\choose j}+{n+2j\choose j-2}\right]{n+2j\choose j+i}
-{n+2j\choose j-1}\left[{n+2j\choose j+i-1}+{n+2j\choose j+i+1}\right].
$$

A binomial coefficient outside its range is zero. In coordinates $x+y,x-y$
each step independently increments or decrements each new coordinate by
one. To enforce the two lower boundaries subtract paths reflected at the
first hit of $x=-1$ or $y=-1$ and add back the double reflection. Convolving
the path counts with themselves counts distinguished visits.

## Recovering orientations

An orbit with exactly one marked site has a sign. Use the representative
$u=(x,y)$ with $x>y$. Positive means $u$ is marked. Negative means its
reflection is marked. For two images with equal folded profiles divide
the singleton orbits into those with unchanged and flipped signs. For an
unchanged orbit $u$ and a flipped orbit $v$ the first possible joint
half-length is

$$
J(u,v)=\max(u_x,v_x)+\max(u_y,v_y).
$$

This equals half the length of a shortest origin-to-$u$-to-$v$-to-origin
walk. A path joining the two representatives can stay strictly on the
same side of the diagonal. The antisymmetric difference in path counts
vanishes on the diagonal. [Contrast.lean](Contrast.lean) uses the positivity
remaining in this half-plane to show strict separation for polarized images.
[Orientation.lean](Orientation.lean) bounds $J$ by $r+\lfloor(r-1)/2\rfloor$
when both sites are inside radius $r$. [Sharp.lean](Sharp.lean) constructs
two images for every $r\ge3$ attaining that bound. With $d=\lfloor(r-1)/2\rfloor$,
they share $(r,0)$ and place the second mark at $(r-d,d)$ or $(d,r-d)$.
Their entire histograms agree before the first joint visit.

For mixed orientations, [Reorient.lean](Reorient.lean) reorients both images
orbit by orbit to make the first one polarized. [LocalContrast.lean](LocalContrast.lean)
shows that the second-moment contrast is unchanged through time $2N$ if
the visible unchanged–flipped pairs all have nonnegative sign product.
Reversing the two images handles the other sign. [Collide.lean](Collide.lean)
proves that at the very first joint length, equality of the second moments
requires interactions of **both signs at that exact length**. In particular,
a unique nearest pair separates the images. Opposite signs need not cancel.

For an exact computational check, denote by $W_{uv}(k)$ the second-moment
loss at length $2k$ for the two-mark image when only $v$ is flipped. For
images with common reflected counts, the difference $S_f-S_g$ is a sum
of these weights over unchanged–flipped pairs, each multiplied by the
product of its orientations in $f$. To see this, expand the square of
the sum of visits. Single-site terms cancel by reflection. Interactions
with a symmetric orbit cancel as well. Interactions involving two singleton
sites with the same change state are invariant under a joint reflection.
The remaining interactions have the stated signs. Each $W$ is nonnegative
by polarization and first becomes positive at $J$. This makes
[orientations.py](orientations.py) a weighted cut search. For each profile,
start from the maximum, achieved by taking every sign positive. Branch on
one sign at a time, fixing the first positive to remove global reflection.
Prune when the required residual is negative or exceeds the total weight
of unresolved edges at any measured length. Recompute both complete moment
sequences directly before accepting a candidate.

## Full histogram enumeration

[direct_search.py](direct_search.py) grows image pairs one shell at a time.
It uses **no** constraints from the first- or second-moment proofs. Encode a
histogram as an integer polynomial evaluated at $B=2^{4n+1}$. The total
number of ordered returns of length $2n$ is at most $4^{2n}<B$, so different
bins cannot carry into one another. Propagate counts over the first $n$
steps, including the initial site and excluding the midpoint. Square each
midpoint polynomial to join independent half-walks, then count the midpoint
once. A new shell mark changes only the term for that very midpoint.
Enumerating subset sums gives the exact new histogram for every extension.

The search joins equal histograms, identifies each image under reflection
and each pair under exchange. Any extension of a reflected prefix can be
reflected back, so these identifications lose no possible continuation.
Once the target radius is reached, the search discards pairs already agreeing
on that radius up to reflection. Later extensions cannot undo agreement in
the smaller ball. At the first empty layer the data determine that radius.
A surviving pair one layer earlier gives a sharp lower bound, since extending
both by zero preserves every earlier histogram.

| Target radius | Survivors at consecutive half-lengths from 0 | Last required length |
|---:|---|---:|
| 1 | 2, 0 | 2 |
| 2 | 2, 6, 0 | 4 |
| 3 | 2, 6, 40, 56, 224, 0 | 10 |
| 4 | 2, 6, 40, 600, 1600, 1280, 0 | 12 |
| 5 | 2, 6, 40, 600, 18240, 105024, 225544, 117472, 0 | 16 |

See [finite.json](finite.json) and [radius-five.json](radius-five.json)
for explicit examples. A different search in [orientation_search.py](orientation_search.py)
uses the common profile result for these small radii. Each strict-upper
representative has one of five states, neutral or one of the two signs in
either family. Swapping families reflects one image. Negating both signs
reflects both images. Exchanging the two images negates the flipped family.
These symmetries allow choosing the first nonneutral site in the unchanged
family and the first sign of each family positive. Requiring both families
inside the target radius is precisely failure of equality in both possible
orientations. The program prunes nonzero second-moment differences by layer.
[full_search.py](full_search.py) restores all assignments to neutral orbits
and checks the full histograms directly. Before the first empty layer this
second method need retain only one witness per length. Its counts describe
a different representation and are not directly comparable to the first table.

For the [radius-five upper bound](radius-five-cross.json),
[radius_five.py](radius_five.py) first retains only signed states compatible
with every measured second moment through length 16. Of 1,083,134 visited
nodes, 720 complete signed states pass that test. For each, the program
extends the neutral orbit choices one layer at a time, discarding every
pair with a different histogram on the current layer. Partial assignments
with identical signed prefixes share the same neutral calculation. No
state has a compatible neutral completion.

## Error model

[Readout.lean](Readout.lean) treats the observation as a multiset with a
fixed number of readings. For equal-sized histograms $A,B$, let $D$ be the
cardinality of multiset difference $A-B$. If an observation can arise from
either image by at most $k$ replacements then $D\le2k$. Conversely keep the
intersection and fill the remaining $D$ slots with $\lfloor D/2\rfloor$
items from $A-B$ and the rest from $B-A$. This constructs the shared
observation displayed in the lab for an unsafe budget. Missing walks,
unequal sample sizes, uncertain path probabilities and physical sensor noise
are outside this model.
