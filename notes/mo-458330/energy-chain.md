# Time derivative of the squared spatial norm

Isaac asks whether absolute continuity of the squared spatial $L^2$ norm implies the chain rule when the two time exponents need not be conjugate. The answer is yes. Nikita Evseev previously gave an argument using spatial slices and integration by parts. The argument below uses the assumed absolute continuity directly. [Question, CC BY-SA 4.0](https://mathoverflow.net/questions/458330) · [Evseev's answer](https://mathoverflow.net/a/458890)

Choose the locally absolutely continuous $L^{p'}$-valued Sobolev representative $F$ and the locally absolutely continuous scalar representative $E$ of $\|F\|_2^2$. For almost every interior time $t$, both representatives are differentiable, $F(t)\in L^p$, and $E(t)=\|F(t)\|_2^2$. Fix such a $t$. The map
\[
L_t(v)=2\int F(x,t)v(x)\,dx
\]
is a bounded linear functional on $L^{p'}$ by Hölder's inequality. For almost every $s$,
\[
[E(s)-L_t(F(s))]-[E(t)-L_t(F(t))]=\|F(s)-F(t)\|_2^2\ge0.
\]
The left-hand side is continuous in $s$, so the inequality holds throughout the time interval. Its derivative vanishes at its minimum $s=t$. This gives $E'(t)=2\int F(x,t)\partial_tF(x,t)\,dx$ for almost every $t$. The argument applies to every finite spatial measure and uses no integrability in time of the product $F\partial_tF$.

## Why absolute continuity is a separate assumption

The stated Bochner hypotheses alone need not even give a continuous representative of the energy. Give the circle normalized arclength. Write $r=p/(p-1)$ for the spatial conjugate and keep $q,q'$ for the two time exponents. Choose
\[
1-1/q'<a<1/q,\qquad d=1/2-1/p>0,\qquad \delta_n=2^{-an/d}
\]
for $n\ge1$. Let $g_n$ be $\delta_n^{-1/2}$ times the indicator of an arc of length $\delta_n$. Its $L^2,L^p,L^r$ norms are respectively $1,2^{an},2^{-an}$.

On $J_n=(1-2^{-n},1-2^{-(n+1)})$, let $\eta_n$ be the triangular hat that vanishes at the endpoints and equals one at the midpoint. Define $F(t)=\eta_n(t)g_n$ on $J_n$ and set $F=0$ elsewhere. Put $\ell_n=|J_n|$. The two relevant time integrals satisfy
\[
\int\|F(t)\|_p^q\,dt \le \sum_n\ell_n\,2^{anq}<\infty,\qquad
\int\|\partial_tF(t)\|_r^{q'}\,dt
=2^{q'}\sum_n\ell_n^{1-q'}2^{-anq'}<\infty.
\]
The piecewise derivative is the Bochner weak derivative. Indeed, its time integral recovers each hat on its interval; every completed hat contributes zero, and $\|F(t)\|_r\to0$ as $t\to1$. The curve also belongs to $L^{q'}_t(L^r_x)$ because it is bounded there and has bounded time support.

On $J_n$ the energy equals the continuous function $\eta_n^2$. Any continuous representative must agree everywhere on each $J_n$, including its midpoint, and continuity forces it to vanish at each shared endpoint. The midpoints and endpoints tend to the same interior time $1$, forcing incompatible limits. This example addresses automatic continuity. The almost-everywhere derivative identity above uses the regularity assumed in the question.

One can also force failure of differentiability on a set of positive measure. Start with $[1,2]$. At stage $n\ge1$, remove the open middle interval of length $\ell_n=2^{-n^2-4}$ from each of the $2^{n-1}$ remaining closed intervals. The total removed length is less than $1/2$, so the residual Cantor set $K$ has positive measure. The components at stage $n$ have equal lengths bounded above by $2^{-n}$ and bounded below by $2^{-n-1}$; these estimates also justify each removal.

Place a full triangular time pulse in every removed interval, now using a spatial profile of $L^2,L^p,L^r$ norms $1,\ell_n^{-a},\ell_n^a$. Such a profile is the normalized indicator of an arc of length $\ell_n^{a/d}$. Outside these intervals set $F=0$. The time-norm estimates reduce to
\[
\sum_{n\ge1}2^{n-1}\ell_n^{\,1-aq}<\infty,\qquad
\sum_{n\ge1}2^{n-1}\ell_n^{\,1-q'+aq'}<\infty.
\]
Both powers of $\ell_n$ are positive. Integrating the piecewise derivative gives $F$ because complete pulses have zero integral and the derivative is Bochner integrable. At almost every $t\in K$ any representative of the energy equals zero. Arbitrarily close to $t$ there are positive-measure subintervals of removed components on which the energy exceeds $1/2$, and changing it on a null set cannot remove those values. Thus every representative is discontinuous at almost every point of $K$ and fails to be differentiable on a set of positive measure.
