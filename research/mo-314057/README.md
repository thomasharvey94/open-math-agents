# Certifying a displacement from a small image patch

For the synthetic 8-bit images below, a single Lucas–Kanade step on a 5 × 5 patch certifies an error below 0.184 pixel on the corner. The same calculation cannot certify a 0.20-pixel tolerance on the nearly straight edge. On the vertical edge, the data leave the vertical displacement free. [Original implementation question](https://mathoverflow.net/questions/314057)

| Patch | Estimated motion in pixels | Actual error | Certified upper bound |
|---|---:|---:|---:|
| Corner | (0.19213, −0.14575) | 0.00895 px or less | 0.18350 px |
| Near edge | (0.18869, 0) | 0.15043 px or less | 4.21982 px |
| Vertical edge | A family of equally good fits | — | No two-coordinate certificate |

For gradient rows $(a_i,b_i)$ and measured brightness differences $z_i$, the five sums are $\sum a_i^2$, $\sum a_i b_i$, $\sum b_i^2$, $\sum a_i z_i$, $\sum b_i z_i$. The [checked project proof](proofs/mo-314057.lean) gives a minimizer for every rank, proves when it is unique, and relates coordinate error to excess least-squares loss. It applies to real arithmetic. Near a singular gradient matrix, forming normal equations in floating point can lose precision. Actual speed depends on the patch size, hardware and implementation. [Project verdict](proof-verdict.json)

## From brightness uncertainty to a motion tolerance

Let $G$ be the observed two-by-two gradient Gram matrix and $m$ the number of pixels. If each brightness equation at the true motion has residual at most $E$ in magnitude and $\det G>0$, the checked least-squares inequality gives

$$\|\hat d-d\|^2\le m E^2\,\operatorname{tr}(G)/\det G.$$

This uses the observed gradients, so the bound still applies when derivative and brightness errors come from the same pixels. In these images the brightness is quadratic and the displacement has length at most $r=1/4$ pixel. If each intensity is rounded with error at most $\eta$, gradient error has Euclidean length at most $\delta$, and the image Hessian has operator norm at most $K$, take

$$E=2\eta+\delta r+Kr^2/2.$$

The [photometric proof](Photometric.lean) derives the quadratic brightness change exactly and bounds the two rounding errors, gradient error and spatial curvature term. Symmetric unit-pixel differences reproduce the unrounded gradients of a quadratic exactly. Rounding an 8-bit intensity gives $\eta=1/2$, hence each measured central-difference coordinate has error at most $1/2$ and $\delta=0.71$ is conservative. The Hessian norm is 9 for the corner and 5 for the near edge. The example assumes brightness constancy under translation, no intensity clipping, and the stated motion-radius bound.

Run `python patch_certificate.py` to regenerate both quantized frames and verify all 25 residual inequalities per nonsingular patch with rational arithmetic. All three patches undergo the same true shift $(0.2,-0.15)$. Run `bash check-photometric.sh` in the pinned Lean environment to check the measurement bound. The [project statement](statements/mo-314057.lean) describes the general one-pass solver separately.
