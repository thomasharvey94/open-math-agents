# Closest-vector decoding for finite-memory channels

[Alexander Chervov's question](https://mathoverflow.net/questions/89035) has two different coefficient models. For symbols from a specified finite alphabet and a short impulse response, the Viterbi equalizer gives the **exact least-squares optimum**. Over all integer vectors, one first needs a discrete search space or another attainment argument. Real singular matrices can fail even to have a nearest integer image.

## Toeplitz channel and Viterbi recursion

Write \(y_t=\sum_{j=0}^L h_j u_{t-j}+\eta_t\) for \(t=0,\ldots,N-1\), with prescribed prior symbols, usually zero. Each candidate input \(u_t\) lies in a known alphabet \(\mathcal A\) of size \(q\ge1\). The memory before time \(t\) is \(s=(u_{t-1},\ldots,u_{t-L})\). Input \(a\) incurs branch cost

$$
c_t(s,a)=\bigl(y_t-h_0a-\sum_{j=1}^L h_js_j\bigr)^2
$$

and updates the memory to \((a,s_1,\ldots,s_{L-1})\). For \(L=0\) the memory is empty. Initialize only the known starting memory, accumulate costs, and keep the lowest-cost predecessor for each new memory. Minimize over final memories or enforce known terminal symbols when the physical model includes them. If the receiver records extra filter-tail outputs, append the appropriate known-input stages and their observations.

Two partial words ending in the same memory have identical future choices and branch costs. Keeping the cheaper predecessor therefore preserves an optimum. Backtracking returns a minimizing word. There are at most \(q^L\) reachable states per time, including the transient with fixed padding, and \(q\) outgoing branches per state. This is \(O(N q^{L+1})\) branch evaluations, plus \(O(L)\) arithmetic per naive branch; fixed-channel state predictions can be tabulated. Two cost layers need \(O(q^L)\) storage, backtracking pointers \(O(Nq^L)\). This is linear in the block length only when the alphabet size and memory are fixed. For independent equal-variance white Gaussian errors the joint negative log-likelihood differs from the sum of these branch costs by a positive scale and a constant. This is precisely [Forney's maximum-likelihood sequence estimator (1972)](https://www2.ensc.sfu.ca/people/faculty/cavers/ENSC805/readings/18it03-forney.pdf).

For **circular convolution**, use the same branches with a closed memory path. For each candidate starting memory \(s_0\in\mathcal A^L\), run the trellis and require \(s_N=s_0\). Take the best result across starts. This direct method uses \(O(Nq^{2L+1})\) branch evaluations. A closed path implies that the initial memory is exactly the periodic prehistory of the emitted word: extend the closed state and symbol trajectories periodically and read back \(j\) shifts to determine the \(j\)-th memory slot. Conversely any circular word gives its closed memory path. This remains valid with a short block \(N<L\). A dense circulant generally has memory comparable with \(N\); diagonalizing it by Fourier transform does not turn the Fourier coefficients of an integer word into independent integer decisions.

## Unrestricted integer symbols

If \(H\) has full column rank, an incumbent integer word \(u_0\) gives residual radius \(R=\|y-Hu_0\|_2\). For any left inverse \(JH=I\), every equally good or better integer word satisfies

$$
|(u-Jy)_i|=|(J(Hu-y))_i|\le \|J_{i,\cdot}\|_2R .
$$

Round the interval endpoints inward to obtain certified finite integer alphabets. In particular \(\|u\|_2\le(\|y\|_2+R)/\sigma_{\min}(H)\). Finite enumeration proves attainment. The banded channel can now use the exact trellis with these bounds, but the alphabet sizes can be large compared with their bit lengths. For a causal triangular Toeplitz filter, \(h_0\ne0\) ensures full rank. For a square circulant, all Fourier eigenvalues must be nonzero for this argument. Rational entries, even in a singular matrix, place the image inside a scaled integer lattice after clearing denominators, hence also guarantee discrete image and attainment. A general real singular design does not.

## Two explicit nonattainment examples

Let \(t=(\sqrt5-1)/2\). Then \(0<t<1\), \(t^2=1-t\), and \(t\) is irrational. The subgroup \(\mathbb Z+t\mathbb Z\) approximates every real scalar \(c\): each \(t^k\) belongs to it by the recursion \((a+bt)t=b+(a-b)t\). Integer multiples of \(t^k\) approximate \(c\) to error below \(t^k\).

* Use the Toeplitz matrix \(H=\left(\begin{smallmatrix}t&t^2\\1&t\end{smallmatrix}\right)\). Its columns are \(u=(t,1)^T\) and \(tu\). At \(v=u/3\) the infimum of squared distances is zero by scalar approximation. Every image has second coordinate \(a+bt\), which can never equal \(1/3\): nonzero integer \(b\) would make \(t\) rational, and \(b=0\) would make \(1/3\) integral.
* Let \(H\) be the real five-by-five circulant with first column \(u=(2,t,-1-t,-1-t,t)^T\), using the convention \(H_{ij}=u_{i-j\bmod5}\). Its columns indexed \(1\) and \(4\) sum to \(tu\), by \(t^2=1-t\). Its integer image therefore contains \((\mathbb Z+t\mathbb Z)u\). Every first coordinate of an image belongs to \(\mathbb Z+t\mathbb Z\), which excludes \(2/3\). Thus \(v=u/3\) again has infimum squared distance zero and no minimizing integer word. The columns sum to zero, so the matrix is singular.

The official Lean pair checks both actual matrices and targets, the Toeplitz identity, membership exclusion, and arbitrarily small positive residuals. The trellis supplement checks optimality at every real budget, the closed-boundary search, the explicit relation between circular blocks and memory states, and the left-inverse coordinate bound. The Python decoder returns a minimizing word and its cost. It matched exhaustive search on 200 exact rational examples with causal and circular boundaries, including blocks shorter than the filter memory.
