# A polynomial size bound for random assignment

Consider selecting $k$ disjoint worker–job pairs in a complete $m$ by $n$
market with independent exponential costs of mean one. Let $F$ be the moment
generating function of the minimum total cost. Its logarithm encodes the
cumulants of the optimal cost. A zero-free disk for $F$ gives a domain where
the Taylor expansion of that logarithm is valid. This is relevant to
approximating uncertainty in the total cost under the model. It gives no
guarantee for a particular organization's historical costs.

[Wästlund, equation (41)](https://arxiv.org/pdf/2602.07563#page=31)
expresses $F$ by a triangular table $L$ with $F(z)=L_{k,k}$. Conjecture 11
asks whether $F$ has no zeros for $|z|<mn/k$. Proposition 16 asserts that
for each fixed $k$ only finitely many dimension pairs can violate this claim.

**Result.** For any $1\le k\le\min(m,n)$, the table has $L_{k,k}\ne0$ for
every $|z|<mn/k$ whenever $m\ge8k^3$. This sufficient threshold is polynomial
in the number of pairs. The theorem leaves the smaller dimensions open.
[Assignment.Table.wide](AssignmentTransform.lean) proves the result directly
from [the division-free recursion](AssignmentTable.lean). Interpreting it
as a theorem about $F$ uses Wästlund's identification of that recursion.

## Transforming the table

Put $t_i=z/[m(n-k+i)]$, $q_i=it_i$, $D_i=1-q_i$ for $1\le i\le k$.
Here $i$ denotes the row number. The disk hypothesis implies $|q_i|<1$
because $in\le k(n-k+i)$. Define

$$
V_{ij}=m^{i-j}L_{ij}\prod_{h=1}^iD_h,\qquad
U_i(y)=\sum_{j=0}^i V_{ij}y^j(1-y)^{i-j}.
$$

Hence $U_0=1$, $U_i(0)=1$, and $U_i(1)=V_{ii}$. With
$\theta=y\,d/dy$ and $T_i=\theta+y(i-\theta)$, the basis polynomial
$B_{ij}=y^j(1-y)^{i-j}$ obeys $T_iB_{ij}=jB_{ij}$ and
$y(i-\theta)B_{ij}=(i-j)B_{i,j+1}$ for $j<i$. The latter operator kills
$B_{ii}$. Substituting these identities in (41) gives

$$
m\{D_i(U_i-U_{i-1})+t_i\theta U_i\}=T_i H_i,\qquad
H_i=U_i-q_i y(1-\theta/i)U_i-D_i y U_{i-1}.
$$

The same formula covers the diagonal by using its own recurrence without
dividing by $m-i$. See [scaling](AssignmentScale.lean),
[basis identities](AssignmentBasis.lean) and [polynomial equation](AssignmentExpand.lean).

## Controlling the nonconstant coefficients

Write $u_{ir}=[y^r]U_i$, $d_{ir}=D_i+q_i r/i$. The polynomial equation
becomes

$$
m(d_{ir}u_{ir}-D_i u_{i-1,r})
 = r [y^r]H_i+(i-r+1)[y^{r-1}]H_i.
$$

For $x=r/i$ and $1\le r\le i$, the scalar bounds
$|d_{ir}|\ge x$ and $|D_i|\le(1+x)|d_{ir}|$ hold. The latter follows from
$(1-x/2)|D_i|\le |d_{ir}|$ and $(1+x)(1-x/2)\ge1$.
Set $R_i=k/i$ for $i>0$. The weighted coefficient norm of a polynomial $P$
is $\|P\|_R=\sum_r|[y^r]P|R^r$. Set $E_i=\|U_i-1\|_{R_i}$ and $E_0=0$.
When $i>1$, $(1+r/i)(R_i/R_{i-1})^r\le1$ by Bernoulli's inequality.
Consequently propagation from the previous row contributes at most $E_{i-1}$.

For $R=R_i\ge1$ we have
$\|T_iH_i\|_R\le iR\|H_i\|_R$ because each degree $j$ contributes a factor
$j+(i-j)R\le iR$. Also
$\|H_i\|_R\le 2R(2+E_i+E_{i-1})$. Using $1/|d_{ir}|\le i$ gives

$$
m E_i\le m E_{i-1}+2k^2(2+E_i+E_{i-1}).
$$

Now $2k^2/m\le1/(4k)$, so $E_{i-1}\le(i-1)/k$ implies $E_i<i/k$.
In particular $|U_k(1)-1|\le E_k<1$, proving the claim.
See [coefficient identities](AssignmentCoeff.lean),
[scalar estimates](AssignScalar.lean) and [stability proof](AssignmentStability.lean).

## Replay

From this directory in the project's pinned Lean environment, run
`bash check_module.sh AssignmentTransform`. The output lists the axioms
for the final theorem. The independent checks in `python check_transform.py`
require SymPy. They compare the original recursion and the transformed
coefficient equations on 200 exact complex rational inputs with matching
sizes up to 20. The test includes both sides of the size threshold.
