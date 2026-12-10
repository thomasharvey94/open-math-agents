# Exact intervals for a universal binary arithmetic coder

Suppose a source first selects one Bernoulli bias uniformly from \([0,1]\), then uses that bias for every independent draw. A compression engineer can use the resulting probabilities as a reference to check arithmetic-coder interval updates for binary data whose bias is unknown.

For an arbitrary infinite reference word \(w\), the theorem computes the probability that a generated word is strictly smaller in lexicographic order. At a position \(n\) where \(w_n=1\), write \(k_n\) for the number of ones in the preceding \(n\) bits. Bits are indexed from zero. The result is
\[
  \Pr(V<_{\rm lex}w)
    = \sum_{n:\,w_n=1}\frac{1}{(n+2){n+1\choose k_n}}.
\]
The events in this sum are disjoint. In the event indexed by \(n\), the first \(n\) bits match \(w\) and the next bit is zero. Under a fixed bias \(p\) its probability is \(p^{k_n}(1-p)^{n+1-k_n}\). Integrating over the uniform prior gives the displayed coefficient. The event in the Lean statement compares bit sequences directly, so no convention for representing dyadic reals is needed.

For a finite prefix of length \(m\) containing \(k\) ones, append all zeros to compute its cumulative lower endpoint. Its interval width is \(1/[(m+1){m\choose k}]\), the mixture probability of that prefix. Half-open intervals give adjacent finite prefixes a common boundary. For example, prefix **1011** occupies \([37/60,\,2/3)\) and has width \(1/20\).

Run **python -I intervals.py** with Python 3 to repeat the exact arithmetic tests. It compares the finite-sum formula against incremental arithmetic coding, which predicts a zero with probability \((\#\text{previous zeros}+1)/(\#\text{previous bits}+2)\). The tests cover all 2,047 prefixes of lengths zero through ten and verify that the intervals at each length partition \([0,1)\). The example assumes a single shared bias for each word. Choosing a new uniform bias for each bit would produce different probabilities.

The [canonical Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-140702.lean) formalizes the Bernoulli-mixture interpretation of the [original series](https://mathoverflow.net/questions/140702).
