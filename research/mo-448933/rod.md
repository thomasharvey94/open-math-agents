# What a discarded conductivity mode changes

In this two-sensor example, retaining both modes gives a **96.6246%** posterior probability that mean conductivity on the left half of the rod is 1.3. Keeping only the larger mode gives **97.4401%**. An operator requiring 97% confidence would reach different decisions with the two models. Both use the same two noisy readings and the same sensor interpolation.

## Field, forward solve and sensors

Consider a steady one-dimensional rod with $-(a u')'=0$, $u(0)=1$ and $u(1)=0$. This steady example isolates parameter truncation from time-discretization error. Conductivity is constant on each quarter of the rod. Its KL expansion is

$$a=1+0.30 Z_1(1,1,-1,-1)+0.08 Z_2(1,-1,1,-1).$$

The two signs are independent and equiprobable. Under the quarter-length weighted spatial inner product the modes are orthonormal, so their variance contributions are 0.09 and 0.0064. Every field is strictly positive. The heat flux is $1/\sum_{j=1}^4(1/(4a_j))$ and the drop across element $j$ is the flux times $1/(4a_j)$. This is the exact piecewise-linear finite-element solution here. The observation operator reads $u(3/16)$ and $u(11/16)$ by interpolating the two surrounding nodal values for each sensor.

The measurement covariance is $0.05^2\begin{pmatrix}1&1/2\\1/2&1\end{pmatrix}$. The synthetic readings are the two-mode predictions for $(Z_1,Z_2)=(1,-1)$ plus $(0.02,-0.025)$, giving approximately $(0.88151892,0.35462981)$. For residuals $(r_1,r_2)$ the negative log likelihood, up to its common constant, is $2(r_1^2-r_1r_2+r_2^2)/(3\cdot0.05^2)$. Multiplying each prior mass by the corresponding likelihood and normalizing gives the exact finite posterior. The [replay](rod.py) encloses the required exponentials using rational alternating-series bounds and repeated squaring.

## Two different posterior comparisons

On the common space of sign pairs, discard the second mode **only in the forward solve** and update the same prior. Its total variation distance from the full coefficient posterior is between 0.3101283 and 0.3101284. For the decision above, which uses only the first sign, the probability changes by about 0.00815.

If the reduced sign posterior is mapped into **one-mode physical fields**, the total variation distance between the resulting field law and the full two-mode field law is exactly **one**. The one-mode law assigns probability one to fields with zero second coefficient. The two-mode law assigns probability zero to that event. The same observation applies when the true omitted coefficient has a continuous distribution and a strictly positive likelihood: a prior-null event remains posterior-null. A finite-mode reconstruction can nevertheless be accurate in a spatial norm or for a selected observable.

## A bound that uses only relative likelihoods

Let $P,Q$ update the same prior with positive likelihoods. If their likelihood ratio ranges between $a^2$ and $b^2$, with $0<a\le b$, then

$$\sup_E |P(E)-Q(E)|\le\frac{b-a}{b+a}.$$

Indeed, write $p=Q(E)$ and integrate the likelihood ratio under $Q$ on $E$ and its complement to obtain $x$ and $y$. Then $P(E)=x/(x+y)$ with $a^2 p\le x\le b^2 p$ and $a^2(1-p)\le y\le b^2(1-p)$. The [Lean proof](PosteriorChange.lean) verifies the resulting inequality. The bound is sharp from the ratio range alone: assign the high ratio to $E$, the low ratio to its complement, and set $Q(E)=a/(a+b)$. In log-likelihood notation the ceiling is $\tanh((\max\Delta-\min\Delta)/4)$. A common offset in the log likelihood cancels. For this example the ceiling lies between 0.5277678 and 0.5277679.

For a bounded field observable $g$ that is $L$-Lipschitz, if truncation changes each field by at most $\varepsilon$ in the chosen norm, add $L\varepsilon$ to the oscillation of $g$ on the truncated fields times the coefficient-space variation bound. This follows by inserting the same approximate field map under both coefficient distributions. It quantifies an observable error even when the two field laws have disjoint supports.
