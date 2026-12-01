# How many Lanczos steps for the smallest eigenpairs?

A single fixed starting vector can require all (d) steps even for **one** smallest eigenpair of a real positive definite matrix with condition number at most 10 and a gap of at least 1. With a random starting vector, fixed eigenvalue accuracy can instead have logarithmic dependence on (d). Eigenvector accuracy additionally depends on eigenvalue separation and the starting overlap. The question did not specify a distribution, gap or accuracy, so none of these iteration counts alone describes a typical input. The following statements concern unrestarted Lanczos in exact arithmetic. [MathOverflow question by user21969, CC BY-SA 3.0](https://mathoverflow.net/questions/90524)

## A worst-case family with an exact ground state

In dimension (dge2) index coordinates from zero and take (b=e_0). Let

[
(Bx)_i=2x_i-x_{i+1}quad(0le i<d-1),qquad A=I+B^	op B .
]

The diagonal entries of (A) are (5,6,ldots,6,2), and the two off-diagonals are (-2). The vector (v=(1,2,ldots,2^{d-1})) spans (ker B), so the simple lowest eigenvalue of (A) is exactly 1. The estimate (|Bx|le3|x|) gives (lambda_{max}le10). For (yinmathbb R^{d-1}), (B^	op y=2(y,0)-(0,y)), whence (|B^	op y|ge|y|). Thus all eigenvalues of (BB^	op) are at least 1. The positive eigenvalues of (B^	op B) are those of (BB^	op), so (lambda_2(A)ge2).

At step (k), the Ritz vectors lie in (mathcal K_k=operatorname{span}{b,Ab,ldots,A^{k-1}b}). Multiplication by this tridiagonal matrix can move support one coordinate right. The rightmost entry of (A^j e_0) equals ((-2)^j) at coordinate (j), for (j<d). These triangular columns prove (mathcal K_k=operatorname{span}{e_0,ldots,e_{k-1}}) for every (kle d).

Every (winmathcal K_k), (k<d), has last coordinate zero. Therefore (Bw=2(w_0,ldots,w_{d-2})-(w_1,ldots,w_{d-1})) has norm at least (|w|), and every early Rayleigh quotient satisfies (R(w)ge2). Moreover, for any unit (w) in this space,

[
left|leftlangle w,rac{v}{|v|}ightangleight|^2
le rac{sum_{j<k}4^j}{sum_{j<d}4^j}
=rac{4^k-1}{4^d-1}<rac14 .
]

Every early Ritz vector thus has acute angle greater than (60^circ) from the target. At step (d) the full space is available and all eigenpairs can be recovered. This example has a nonzero initial overlap (1/sqrt{(4^d-1)/3}), so it excludes a sublinear deterministic guarantee even if exact orthogonality is ruled out.

## What a gap and overlap buy

Let (A) be symmetric with ordered eigenvalues (lambda_1<lambda_2lecdotslelambda_d) and orthonormal eigenvectors (u_i). Write (g=lambda_2-lambda_1), (L=lambda_d-lambda_1), and (a=|langle b,u_1angle|>0) for a unit start (b). Let (w_k) be a unit smallest Ritz vector with value (	heta_k). For any polynomial (p) of degree less than (k) with (p(lambda_1)=1), put (	au=max_{ige2}|p(lambda_i)|). Then

[
gsin^2angle(w_k,u_1)
le	heta_k-lambda_1
le L,	au^2,rac{1-a^2}{a^2}.
]

For the left inequality, expand (w_k) in the eigenbasis and retain the gap on every component orthogonal to (u_1). For the right inequality, (y=p(A)binmathcal K_k), (|y|^2ge a^2), and (langle (A-lambda_1 I)y,yanglele L	au^2(1-a^2)). Ritz minimization gives the result. Thus an eigenvalue error at most (gdelta^2) suffices for a sine-angle error at most (delta). A small absolute eigenvalue error alone can be compatible with nearly orthogonal vectors if the gap is small.

For instance (p(t)=((lambda_d-t)/L)^{k-1}) gives (	aule(1-g/L)^{k-1}). A Chebyshev filter gives the better (	aule1/T_{k-1}((L+g)/(L-g))) when (0<g<L), by mapping ([lambda_2,lambda_d]) onto ([-1,1]). When (g=L) there are only two distinct eigenvalues and one linear filter suffices. These estimates quantify why a well-aligned start can converge quickly. The explicit tridiagonal example has an exponentially small (a).

Suvrit's comment points to Kuczyński and Woźniakowski. They study the largest eigenvalue with a randomly chosen start and bound the average relative Lanczos error by (O((log d/k)^2)). For bottom eigenvalues one can apply their estimate to (sI-A) for any valid (s>lambda_d). This leaves Krylov spaces unchanged and converts a relative error for (s-lambda_1) to an additive error at scale (s-lambda_1). With a lower bound on (g), the preceding inequality converts the resulting eigenvalue estimate into an angle estimate. This accounts for the logarithmic dimension dependence in the author's follow-up. [Kuczyński and Woźniakowski, SIAM J. Matrix Anal. Appl. 13 (1992), 1094–1122](https://doi.org/10.1137/0613066)

For an explicit high-probability eigenvector bound, suppose (b) is uniform on the real unit sphere in dimension (dge2). In an eigenbasis write (b=G/|G|) with independent standard normal coordinates, and put (S=sum_{i=2}^d G_i^2). For (0<t<1), the event (a<t) is (|G_1|<tsqrt{S/(1-t^2)}). Conditional on (S), bound the Gaussian density by (1/sqrt{2pi}), then use (mathbb Esqrt Slesqrt{d-1}). This gives

[
Pr(a<t)le sqrt{2(d-1)/pi},rac{t}{sqrt{1-t^2}} .
]

In particular, (agedelta/sqrt d) with probability at least (1-delta) for (0<delta<1). On this one event, for all (kge1) and (0<g<L), the Chebyshev bound yields

[
sinangle(w_k,u_1)le
rac{2}{delta}sqrt{rac{Ld}{g}},
exp!igl(-2(k-1)sqrt{g/L}igr).
]

Indeed (operatorname{arcosh}((L+g)/(L-g))=2operatorname{artanh}sqrt{g/L}ge2sqrt{g/L}) and (T_j(cosh z)=cosh(jz)ge e^{jz}/2). Thus a target sine error (etain(0,1)) needs at most (1+lceilrac12sqrt{L/g}log(2sqrt{Ld/g}/(deltaeta))ceil) steps on this event, with (d) steps always sufficient for the simple ground state when the starting overlap is nonzero. This gives the requested logarithmic dimension dependence under a specified start distribution and a fixed relative gap (g/L). It also exhibits the cost of demanding an accurate eigenvector for a small gap.

For several eigenpairs, gaps between eigenvalues or between a cluster and the rest of the spectrum matter. If the preceding eigenvectors are known, restriction to their orthogonal complement gives the same estimates for the next smallest eigenvector using the normalized projected start. When an eigenvalue is repeated, every (p(A)b) projects onto its eigenspace as (p(lambda)) times the projection of (b). A single-vector Krylov space can supply at most one direction there regardless of the number of steps. Recovering a basis of a multiple eigenspace requires additional independent starting directions. An individual target vector inside an unspecified multiple eigenspace is not uniquely determined by the matrix.
