# Exact minimum number of Gaussian calibration readings for a target error

For every integer $n\geq1$, **exactly $2n$ readings** are necessary and sufficient to guarantee worst-case expected squared error at most $n/(n+2)$ in the specified model. Each reading has independent standard Gaussian noise and its fixed measurement row has Euclidean norm at most one. The unknown coefficient vector has Euclidean norm at most one. The necessity applies to every fixed array and every measurable reconstruction rule, including nonlinear ones.

For instance, an eight-coefficient instrument can meet a risk target of $0.8$ with 16 readings by measuring each coordinate twice and shrinking the averaged vector. Every 15-reading design has worst-case risk at least $0.80662262$. This is an exact decision on the reading budget even though the precise unrestricted minimax risk for a given budget need not equal its linear upper bound.

## Lower bound for arbitrary designs and estimators

Let $\lambda_1,\ldots,\lambda_n$ be the eigenvalues of $A^TA$, counting zeros. Since each row has norm at most one, $\sum\lambda_i\leq m$. Choose the uniform prior on the $2^n$ signals with coordinates $\pm1/\sqrt n$ in the right-singular basis of this particular design. All signals have unit norm. Orthogonal changes of coordinates preserve the independent standard Gaussian noise. The posterior factors into independent binary-input channels of signal-to-noise ratios $s_i=\lambda_i/n$ (a null direction is an unobserved uniform bit). The worst-case risk of any estimator is at least the Bayes risk for this prior,

$$\frac1n\sum_{i=1}^n b(s_i),\qquad b(s)=\mathbb E\big[(X-\mathbb E[X\mid\sqrt s X+Z])^2\big],$$

where $X$ is uniform on $\{-1,1\}$ and $Z$ is independent standard normal. Using a different prior for different fixed designs is legitimate because each resulting inequality holds for all estimators on that design. The following calculations use the classical Gaussian posterior-mean formula. [Guo, Wu, Shamai and Verdú, *Estimation in Gaussian Noise*](https://arxiv.org/abs/1004.3332)

The scalar observation has density $\varphi(y)e^{-s/2}\cosh(\sqrt s\,y)$ and posterior variance $\operatorname{sech}^2(\sqrt s\,y)$. Hence $b(s)=e^{-s/2}\mathbb E[\operatorname{sech}(\sqrt s Z)]$. The Fourier transform of $\operatorname{sech} x$ is $\pi\operatorname{sech}(\pi t/2)$ using frequency $t$. Indeed $u=e^{2x}$ transforms its Fourier integral to Euler's beta integral with parameter $(1-it)/2$, giving $\pi/\sin(\pi(1-it)/2)$. Fourier inversion and the Gaussian characteristic function now give

$$b(s)=\int_0^\infty e^{-s(1+t^2)/2}\operatorname{sech}(\pi t/2)\,dt.$$

The weight integrates to one. This positive mixture of exponentials is decreasing and convex. Jensen's inequality and the trace constraint therefore give the design-uniform lower bound $b(m/n^2)$. A quick elementary alternative follows from $\log\cosh x\leq x^2/2$, giving $b(s)\geq e^{-s/2}/\sqrt{1+s}$.

## Why two readings per coefficient are enough and one fewer fails

For $m=2n$ take two independent readings of every coordinate. Multiply the average by $2/(n+2)$. The squared bias is at most $n^2/(n+2)^2$ and the total variance is $2n/(n+2)^2$, attaining the risk target. Since an extra zero row can always be ignored, necessity only requires showing $b((2n-1)/n^2)>n/(n+2)$.

Let $T$ have density $\tfrac12\operatorname{sech}(\pi t/2)$ on the real line. Its characteristic function is $\operatorname{sech} u$ by the same Fourier formula above. Its even moments through order six are $1,5,61$ from the Taylor series at zero. Thus $Y=(1+T^2)/2$ has first, second and third moments $1,2,10$. The cubic Taylor lower bound on $e^{-sY}$ yields

$$b(s)\geq L(s)=1-s+s^2-5s^3/3.$$

For $n\geq9$, put $k=n-9$. Multiplying $L((2n-1)/n^2)-n/(n+2)$ by the positive denominator $3n^6(n+2)$ gives

$$3k^5+113k^4+1597k^3+10167k^2+25973k+10207>0.$$

For $n=1,\ldots,8$ the [numerical certificate](reading_budget.py) checks the same strict inequality using a lower bound on $b$ itself. The quadrature uses exact integer endpoints. The result also gives a general test for other budgets: whenever a design with $m$ unit rows satisfies $A^TA=(m/n)I$ and $b((m-1)/n^2)>n^2/(n^2+m)$, the minimum number for that risk target is exactly $m$. Under that design the estimator $A^Ty/(n+m/n)$ has risk at most $n^2/(n^2+m)$ by direct bias and variance calculation.

The [Lean algebra check](BudgetAlgebra.lean) verifies the polynomial inequality for every dimension of at least nine and the matching repeated-coordinate risk formula. Run its [replay script](check.sh) with the path to the project's pinned Mathlib checkout.

## Verifying the integral without simulation

Run `python -I reading_budget.py`. Composite Simpson integration on $[0,20]$ uses step $h=1/256$. For $a=\pi/2$, the fourth derivative in $t$ of the integrand is bounded in absolute value by $3s^2+6sa^2+5a^4$. To see this, the integrand equals $e^{-s/2}$ times the characteristic function of $\sqrt{s}Z+W$, where $W$ is independent with characteristic function $\operatorname{sech}(at)$. Its second and fourth moments are $a^2,5a^4$ by differentiation at zero. Differentiating the characteristic function four times gives the asserted bound from the fourth moment of the sum. Simpson's error is at most $20h^4$ times that bound divided by 180. For $t\geq20$ use $\operatorname{sech}(\pi t/2)\leq2e^{-3t/2}$. The exponential starting values use rational alternating series, the bound on $\pi$ uses Machin's identity, and all products are rounded outwards. No confidence level enters this certificate.

## High-precision calibration

For eight coefficients and a worst-case squared-error target of $0.01$, every fixed unit-row design needs **at least 6,238 readings**. Taking 792 readings of each coordinate gives **6,336 readings that suffice**. For 32 coefficients and the same risk, the corresponding interval is 100,801 to 101,376. These are bounds on the optimum for arbitrary reconstructions. The binary prior above becomes a weak test at high signal-to-noise ratios, so this calculation uses a smooth prior supported throughout the ball.

Let $g$ vanish at the boundary of the unit ball and use the density proportional to $g^2$. Its Fisher information trace is $I_g=4\int |\nabla g|^2/\int g^2$. Project any estimate into the unit ball to bound its loss without increasing its risk. Integration by parts against the joint density of parameter and observation gives $\mathbb E[(\hat x-x)\cdot\nabla_x\log p(x,y)]=n$; the boundary term vanishes and $\hat x$ is a function of $y$ alone. The observational score has conditional mean zero and squared norm expectation $\operatorname{tr}(A^TA)$. Cauchy–Schwarz therefore gives the Bayesian information bound $\sup_x R(x)\geq n^2/(m+I_g)$. This proof also handles zeros of $g$ in the interior by interpreting scores almost everywhere.

Put $u=|x|^2$, $\nu=n/2$ and $g(x)=\sum_{i=1}^6 c_i(1-u)^i$. The information is the Rayleigh quotient $c^TEc/(c^TMc)$ with

$$M_{ij}=B(\nu,i+j+1),\qquad E_{ij}=16ij B(\nu+1,i+j-1).$$

All entries are rational because $B(x,k)=(k-1)!/[x(x+1)\cdots(x+k-1)]$ for positive integers $k$. A few inverse iterations select a polynomial, and the exact quotient for that polynomial certifies the lower bound regardless of its proximity to the optimizer. For risk target $\tau$, the necessary count is $\lceil n^2/\tau-I_g\rceil$. A repeated-coordinate design with $k$ readings per coordinate and linear shrinkage attains risk $n/(n+k)$. The [integer and rational replay](high_precision.py) computes both endpoints.
