# Which projection should a phantom test add?

A reconstruction software team can use this small CT-inspired line-sum benchmark to test whether its software detects an ambiguous input, recovers a mask despite detector errors, and handles a lost view. It uses 90 synthetic patterns. The small size lets us check every pair, including rare failures that random tests might miss.

**In this model, 17 bins in two views suffice to handle two arbitrary faulty readings.** The two conventional diagonal sums alone use 14 bins but can fail even with perfect measurements. To handle a whole missing view as well as two faulty readings, 27 bins suffice and no smaller plan in the menu works.

## Model

Each phantom is a 4 by 4 binary mask with two occupied cells in every row and every column. The row and column totals are given exactly and are identical across the whole family. They are excluded from the bin budget. Let x increase to the right and y downwards from zero. A view (a,b) groups pixel centers by detector index

~~~text
t = a*x + b*y - 3*min(b,0).
~~~

The reading is four times the number of occupied pixels in the bin. Include every index from zero to 3(a+|b|), even when empty. The available views are numbered from zero.

| View | (a,b) | Bins |
|---|---|---:|
| 0 | (1,1) | 7 |
| 1 | (1,−1) | 7 |
| 2 | (1,2) | 10 |
| 3 | (1,−2) | 10 |
| 4 | (2,1) | 10 |
| 5 | (2,−1) | 10 |

Good readings can each have an additive error of up to one unit in either direction. At most r readings across all retained bins can be arbitrary, with unknown locations. A missing view has a known identity and its bins are excluded before decoding. Each view is selected at most once.

This discrete projection groups pixel centers with equal weights. It omits path length, beam width, photon statistics, scatter and other physical effects. Bin count here is a computational cost surrogate. It gives no estimate of radiation dose, scan time or clinical image quality. No patient data or clinical decisions are involved.

## Why the threshold is exact

Two unequal noiseless bins differ by at least four units, so their good-reading intervals cannot overlap. If two masks can both explain an observation, every differing bin must be faulty for at least one mask. With r faults per candidate there can be at most 2r differing bins.

Conversely, split any set of at most 2r differences into two groups of size at most r. Use one mask's readings on one group and the other mask's on the rest. This constructs an observation consistent with both. Thus the smallest pairwise Hamming distance D must exceed 2r. A zero distance means there is no unconditional recovery even without faults.

| Views | Bins | D | Maximum faults guaranteed |
|---|---:|---:|---:|
| 0 and 1 | 14 | 0 | None, even exact data can collide |
| 0 and 3 | 17 | 5 | 2 |
| 2 and 3 | 20 | 6 | 2 |
| 0, 3 and 5 | 27 | 10 | 4 |
| 0, 3 and 5 after any one known deletion | 27 planned | 5 worst case | 2 |
| All six | 54 | 22 | 10 |

Every single view has a collision. A plan with fewer than 17 bins can use at most the two short diagonal views, or a single longer view. The diagonal pair has a collision between masks 7 and 16 in [projection.json](projection.json). No view pair can reach distance seven. The distance-five example for views 0 and 3 is attained by masks 8 and 31, so a shared observation becomes possible at three faults.

For one known view loss, at least three views are required. A triple costing less than 27 bins necessarily includes both short diagonal views, which can be left alone after the long view drops out. The triple 0, 3, 5 leaves distances 5, 5 and 6 depending on the missing view. All 64 subsets are checked in the programs.

## Reproduce

Run with Python 3.10 or later and the standard library.

~~~sh
python projection.py --verify
python test_projection.py
python erasure.py --lost 1 --errors 2 --check
~~~

The decoder accepts integer observations in the order obtained by concatenating views in the given list, each with ascending bin indices. It returns all compatible masks. An empty answer means the model and fault budget cannot explain the data. Multiple answers are an explicit ambiguity.

~~~python
from projection import design, signature, collision, decode
data = design()
views = [0, 3]
u, v = [signature(data["readings"][i], views) for i in (8, 31)]
obs = collision(u, v)
print(decode(data, views, obs, 3))  # includes both 8 and 31
~~~

[The tests](test_projection.py) independently enumerate all 12,870 supports with eight marked cells, retain 90, re-count 540 projections line by line and recompute the distances on 4,005 pairs with bitsets. They also test 64 ambiguity witnesses and 5,040 decodes at the guaranteed error limit. [The view-loss search](erasure.py) checks 84 combinations of deletion and error budgets using a second method that sorts the number of differing bins by view for each pair.

[Phantom.lean](Phantom.lean) checks the family size and exact distances of the 17-bin and 20-bin example pairs. [Catalog.lean](Catalog.lean) checks witnesses bounding all ordered pairs from above. Repeating the same view in this witness table proves a single-view collision. The Lean files use unscaled line counts because multiplying by four preserves differences. The algebra relating distances to noise and the Python implementation are separate from these kernel checks.

The files were checked with Lean 4.33.1. Set MATHLIB_PROJECT to the built Mathlib checkout at revision 0df444a360eaa60ab8c11dca51a86af692955474, put the matching Lean and Lake on PATH and run `bash check_module.sh Catalog`. The JSON report and scripts are independent of the Lean installation.
