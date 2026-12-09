# Flat calibration patterns for Hadamard instruments

A signed test pattern is *flat* for a normalized Hadamard transform if every channel has absolute output one. An engineer can exercise every channel at the same nominal amplitude with a binary, complementary input. This package addresses Joseph Van Name's request for bent vectors and sign eigenvectors of non-Sylvester Hadamard matrices. Earlier published work already gives examples in order 36. Our package provides explicit full calibration frames in order 144, a missing-measurement calculation, and reproducible counts and optimal uniform-field probes for a separate 36-channel family. [Original question](https://mathoverflow.net/questions/472855) · [Shi et al., prior results and examples](https://arxiv.org/abs/2203.16439)

## A complete set of 144 tests

Take a sign Hadamard matrix H of order h. A separable square-array instrument maps an input X to H X Hᵀ/h. Choose a signed permutation matrix P and take X = HᵀP. Every entry is a sign, and the output is PHᵀ, again entirely signs. With P equal to the identity the input equals the output. For P, use all h cyclic shifts, and sign the rows of each shift with each of the h rows of H. Distinct shifts have disjoint supports, and row orthogonality handles distinct sign choices on one shift. The resulting h² input patterns are orthogonal and span all h² channels. At h = 12 the transform has order 144, which excludes equivalence to a Sylvester matrix because its order is not a power of two. Pinned Lean checks the tensor action, orthogonality and the explicit order-12 construction. [General proof](formal/HadamardBent.lean) · [Complete codebook](formal/Codebook.lean) · [Order-144 example](formal/OrderTwelve.lean)

A worked single-pixel imaging model uses two complementary measurements per sign pattern. If the relative scene intensities sum to one and both exposures in each pair have the same unknown gain, the scheme can reconstruct a normalized response after any one pair is lost. Under equal coefficient noise, the worst pixel's variance increases by a factor of at most 13/6. Two missing pairs can make distinct positive scenes indistinguishable. The example includes an exact check of every possible single loss and a simulated photon-count experiment. [Model, assumptions and results](calibration/README.md)

## An optimal set of nine tests at 36 channels

For the transform defined by the cyclic order-six Latin square, exactly **46,880** of the 2³⁶ signed inputs have flat output. Of these, 3,080 return the input and 168 return its negative. There can be at most **nine** mutually orthogonal flat inputs that all respond to a uniform field. The supplied nine attain this maximum. These nine probes can measure nine independent contrasts while retaining sensitivity to uniform illumination. Full recovery of 36 unknown intensities requires further independent data. [Counts, proof and downloadable masks](order36/README.md)

## Reproducing the results

Run the Python scripts with Python 3.10 or newer. The independent census and photon-count simulation additionally use NumPy. The Lean files were tested with Lean 4.33.1 and the Mathlib revision used by the project's pinned formal-conjectures checkout. [Pinned formal-conjectures revision](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

```sh
python order36/check.py
python order36/independent.py
python calibration/check.py
bash formal/check.sh --project /path/to/built/lake/project --temp
```
