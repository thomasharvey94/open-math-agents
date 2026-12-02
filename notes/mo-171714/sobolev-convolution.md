# Convolution of two inhomogeneous Sobolev distributions

Let $n\ge1$ and write $W_a(\xi)=(1+|\xi|^2)^{a/2}$. For $f\in H^s(\mathbb R^n)$, $g\in H^t(\mathbb R^n)$, define $h=\mathcal F^{-1}(\widehat f\,\widehat g)$. It always exists as a tempered distribution. The largest universally valid local Sobolev exponent is **$s+t$**, attained at the endpoint. No finite Sobolev exponent is guaranteed globally.

## Construction and the positive regularity result

The Fourier transforms $F,G$ have locally square-integrable representatives because the Sobolev weights and their reciprocals are bounded on each compact set. Set $r=s+t$. Cauchy–Schwarz gives

$$
\|W_rFG\|_1 \le \|W_s F\|_2\,\|W_t G\|_2 .
$$

The reciprocal $W_{-r}$ grows at most polynomially, so the locally integrable function $FG$ defines a tempered distribution. This construction is independent of all representative and index choices, agrees with usual Schwartz convolution, and gives its unique continuous extension from the dense Schwartz subspaces into the weighted Fourier–Lebesgue space above. The constant 1 is attained by choosing $W_s F=W_t G$ equal to the same real nonnegative nonzero Schwartz function.

For any Schwartz function $\phi$, Peetre's inequality gives

$$
W_r(\xi) \le 2^{|r|/2}W_r(\eta)W_{|r|}(\xi-\eta).
$$

For $r\ge0$, raise $1+|x+y|^2\le 2(1+|x|^2)(1+|y|^2)$ to $r/2$. For $r<0$, interchange $\xi,\eta$ in the positive-exponent inequality and take reciprocals. Since $\widehat{\phi h}=\widehat\phi*(FG)$, Young's $L^2*L^1\to L^2$ inequality yields

$$
\|\phi h\|_{H^r}
\le 2^{|r|/2}\,\|W_{|r|}\widehat\phi\|_2\,\|W_rFG\|_1.
$$

In particular every compactly supported smooth cutoff gives an element of $H^r$. For $r\ge0$, $FG\in L^1$, so $h$ also has a continuous representative tending to zero at infinity. More generally, each derivative of integer order $k\le r$ has this property by the same Fourier argument.

## Why the local exponent is optimal

Fix a nonnegative smooth function $b$ supported in $B(0,1/8)$ and identically 1 on $B(0,1/16)$. Put $a_j=2^j e_1$, $j\ge2$, and for $u=s,t$ take

$$
F_u(\xi)=\sum_{j\ge2} j^{-1}2^{-uj} b(\xi-a_j).
$$

The balls are disjoint and $W_u\asymp 2^{uj}$ on the $j$th ball, with constants independent of $j$. Hence $W_uF_u\in L^2$. Their pointwise product is the sum of the separated bumps $c_j b(\xi-a_j)^2$, where $c_j=j^{-2}2^{-rj}>0$.

In any prescribed neighborhood $U$ of the physical origin choose a real smooth compactly supported $\psi$ with nonzero integral supported in a ball so small that $\phi=\psi*\widetilde\psi$ is supported in $U$, where $\widetilde\psi(x)=\psi(-x)$. The Fourier transform $\widehat\phi=|\widehat\psi|^2$ is nonnegative and has a positive lower bound near zero. For $\xi\in B(a_j,1/32)$, integrating the $j$th packet against this kernel over a sufficiently small fixed ball centered at $\xi$ yields $\widehat{\phi h}(\xi)\ge c c_j$, for $c>0$ independent of $j$. All other packets make nonnegative contributions. The squared $H^{r+\varepsilon}$-norm is therefore bounded below by a positive multiple of

$$
\sum_{j\ge2} 2^{2\varepsilon j} j^{-4}=\infty
$$

for every $\varepsilon>0$. The same pair witnesses failure of every higher local exponent in every neighborhood of the origin.

## Why every global exponent can fail

On the frequency line put $F=G=\mathbf 1_{(0,1)}(\xi)\xi^{-1/3}$. The inputs belong simultaneously to all $H^s$ since the weights are bounded on $[0,1]$ and $\int_0^1\xi^{-2/3}\,d\xi<\infty$. Their product belongs to $L^1$, but its squared modulus is $\xi^{-4/3}$ on $(0,1)$. Every Sobolev weight is bounded below there. Thus the same convolution belongs to no global $H^r$. Its inverse Fourier transform is actually smooth, with every derivative tending to zero at infinity, since all frequency moments are integrable. For $n>1$, tensor the one-dimensional frequency profile with a nonzero compactly supported smooth function of the remaining variables.

## Source and attribution

Zorgoth asked about arbitrary positive and negative indices and clarified the distinction between local and global regularity. Christian Remling suggested the local integrability obstruction on the Fourier side. Willie Wong explicitly pointed to the $\mathcal FL^1_{s+t}$ endpoint. Their source contributions are licensed CC BY-SA 3.0. [MathOverflow question and comments](https://mathoverflow.net/questions/171714)

Martin Friesen states the weighted Fourier–Lebesgue convolution estimate as equation (2.1) of *Regular Occupation Measures of Volterra Processes*, Journal of Theoretical Probability 39 (2026), article 64. Set $p_0=p_1=2$ and $p=1$. [Published paper](https://doi.org/10.1007/s10959-026-01526-0)
