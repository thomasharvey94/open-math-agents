# Exact flat-mask census at order 36

A mask has one sign per cell of a six-by-six square. For distinct cells sharing a row, column or Latin symbol, set their transform entry to −1. All other entries, including diagonal entries, are +1. This is the usual symmetric Hadamard construction from an order-six Latin square. Each row has 15 negative entries and sums to six. The program checks every pair of rows for orthogonality before enumerating masks. [Classical construction](https://www.sciencedirect.com/science/chapter/edited-volume/abs/pii/B978012189420750027X) · [McKay's twelve main-class representatives](https://users.cecs.anu.edu.au/~bdm/data/latin.html)

### Results

Each count includes both signs of a mask. Flat means every output of H/6 is ±1. The last two columns count inputs for which the output is exactly the input or its negative. These are counts for the twelve displayed transforms. Permuting cells transports inputs and outputs together. Independent row or column sign changes preserve the total number of flat masks and can change the eigenvector counts.

| Main class in file order | Flat inputs | Positive eigenvectors | Negative eigenvectors |
|---:|---:|---:|---:|
| 1 | 10,656 | 992 | 60 |
| 2 | 14,048 | 1,136 | 60 |
| 3 | 11,618 | 1,190 | 60 |
| 4 | 46,880 | 3,080 | 168 |
| 5 | 9,792 | 1,272 | 60 |
| 6 | 9,840 | 1,320 | 60 |
| 7 | 46,880 | 3,080 | 168 |
| 8 | 7,120 | 1,272 | 60 |
| 9 | 7,594 | 1,326 | 60 |
| 10 | 6,660 | 1,076 | 60 |
| 11 | 8,096 | 1,248 | 60 |
| 12 | 7,460 | 1,244 | 60 |

### Why the search is exhaustive

For a square integer transform satisfying HᵀH = s²I and any sign input x, the sum of squared outputs of Hx is n s². If every output is an odd multiple of s, each square is at least s², so equality forces every absolute output to equal s. At s = 6 this gives an exact filter using divisibility by three and residue two modulo four. The equivalence and the energy argument have been checked in Lean. [Formal criterion](FlatCriterion.lean)

Normalize columns so that the first row is positive and write the normalized input as 1−2z with binary z. The normalized row sums are 36 or zero. Every pair of rows differs in 18 positions, so all output dot products agree modulo four. Thus weight(z) must be odd, and the remaining tests are precisely Hz = 0 modulo three for the normalized matrix. Fixing the first input sign chooses one representative from each antipodal pair. The first implementation enumerates 17 and 18 free bits on opposite sides, matching ternary column sums and parity. Each returned input is checked by direct multiplication. The independent implementation row-reduces modulo three, enumerates binary values of the free coordinates and reconstructs the pivots. Both methods returned identical sets of masks for all twelve representatives. [Meet-in-the-middle implementation](census.py) · [Independent elimination](independent.py) · [Counts by input weight](census.json)

### Optimal sensitivity to a uniform field

In the original row-regular transform, write a flat input as x = 1−2z and let w count its negative cells. Every entry of Hz is 0 or 6, since H1 = 6 and Hx has entries ±6. Modulo two, each entry of Hz is congruent to w, so w is even. Sum the six equations along a row of the Latin square. A selected cell inside this row contributes −4 to the sum, from one diagonal and five neighbours. A selected cell outside it contributes 2, from two neighbours and four other cells. Hence the sum is 2w−6wᵣ, where wᵣ counts the selected cells in that row. It is divisible by six, so w is divisible by three as well. Therefore the mask's response to a uniform field, 36−2w, is a multiple of 12.

For mutually orthogonal sign masks xᵢ, the vectors xᵢ/6 are orthonormal. Bessel's inequality applied to the all-one vector gives Σᵢ (Σⱼ xᵢⱼ/6)² ≤ 36. Each nonzero response accounts for at least four units, so at most nine can coexist in any orthogonal set. For the cyclic square L(r,c) = r+c modulo six, shifting one certified pattern by zero, two or four along each axis supplies all nine. Every mask has 12 negative entries, every pair differs in exactly 18 entries and every output has absolute amplitude one after normalization. Their sums are all 12. The independent entry-by-entry check also verifies the signs of the outputs. [Nine input/output masks](nine-masks.json) · [Generator](dc_probes.py) · [Verification](check.py)

Hexadecimal masks encode a negative sign by a one bit. The least significant bit is row 0, column 0. Bit 6r+c is row r, column c. The nine examples use the explicitly given cyclic square, so the coordinate convention does not depend on the downloadable main-class representative.
