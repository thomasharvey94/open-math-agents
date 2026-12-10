# How much information survives ten percent readout noise?

Take a free-boundary 3-by-24 spin array and independently flip each measured bit with probability 0.1. For coupling magnitude $|\beta J|=\log(2)$, the input–output mutual information per site is **between 0.149065 and 0.150711 bit** when all couplings favor agreement. When alternate columns have vertical bonds favoring disagreement, it is **between 0.420102 and 0.420781 bit**. A readout designer with a target of 0.25 bit per site can distinguish these two specified source models. The quantity is mutual information for the given source and channel.

| Previous noisy rows retained | All bonds favor agreement | Alternate vertical columns favor disagreement |
|---:|---:|---:|
| 0 | [0.128541, 0.346011] | [0.377705, 0.496702] |
| 1 | [0.147062, 0.165415] | [0.417272, 0.426657] |
| 2 | [0.149065, 0.150711] | [0.420102, 0.420781] |

Each interval is rounded outward. All 72 spins have zero external field. At fixed temperature the preferred pair configuration has weight four relative to its alternative. In the second array the product of coupling signs around every elementary square is negative, so the spins cannot simultaneously satisfy all bonds.

## Conditioning on a separating row

Let $X_r$ be the hidden row of spins and $Y_r$ its noisy reading, indexing rows from zero. For an integer memory $k$, put $s=\max(0,r-k)$. The chain rule and conditioning give

$$H(Y_r\mid Y_{s:r-1},X_{s-1})\ \le\ H(Y_r\mid Y_{0:r-1})\ \le\ H(Y_r\mid Y_{s:r-1}).$$

Omit the hidden row on the left when $s=0$. For $s>0$, first condition the middle quantity on $X_{s-1}$. That row separates the future hidden spins and their readouts from earlier readouts in the nearest-neighbor grid. Sum these bounds over the rows and subtract $72 h_2(0.1)$, the known conditional entropy of the readout given the entire input. This finite-array calculation includes both ends of the strip. The separation argument also applies to row-dependent couplings. Hidden-Markov and two-dimensional strip entropy bounds have precedents in the information-theory literature. [Hidden Markov entropy bounds](https://web.stanford.edu/~tsachy/pdf_files/afteroahmp.pdf#page=49) · [Two-dimensional conditioning bounds](https://cmrr-star.ucsd.edu/static/pubs/sir_2d.pdf#page=3)

## Numerical certificate

The [replay](strip.py) builds a transfer matrix for each row, using integer bond weights. Forward and backward products give the exact probability masses for every local context, including the effect of all unobserved rows on either side. Readout weights come from the independent binary channel and are integers after a common rescaling. A context with outcome weights $w_y$ and total $W$ contributes $W\log_2 W-\sum_y w_y\log_2 w_y$ before normalization. The replay encloses each logarithm using the adjacent representable values around Python's correctly rounded natural logarithm, then uses rational arithmetic and outward integer rounding. For a 2-by-3 array, an independent sum over all input and output configurations checks both signs of coupling and the full-history limit. Time and storage for the local histories grow exponentially with width and retained history. [Decimal logarithm specification](https://docs.python.org/3/library/decimal.html#decimal.Decimal.ln)
