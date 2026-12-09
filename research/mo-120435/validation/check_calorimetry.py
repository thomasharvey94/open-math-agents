"""Cross-check sharp feasible intervals with a separate linear program."""
from itertools import product
from random import Random

import numpy as np
from scipy.optimize import linprog

from calorimetry import Q, conduction_power, near, orientation_pair, point, sharp_orientation_pair


def linear_oracle(readings, drift, bias):
    # Variables are the four true, unbiased powers, orientation bias and fluid excess.
    inequalities = np.array([[1,-2,1,0,1,1],[0,1,-2,1,1,1]],dtype=float)
    bounds = [(float(x.lo),float(x.hi)) for x in readings]+[(-float(bias),float(bias)),(None,None)]
    result = []
    for sign in (1,-1):
        solution = linprog([0,0,0,0,0,sign], A_ub=np.vstack([inequalities,-inequalities]),
                           b_ub=[float(drift)]*4, bounds=bounds, method="highs")
        if solution.status == 2:
            return None
        if not solution.success:
            raise ArithmeticError(solution.message)
        result.append(solution.x[-1])
    return result


def main():
    rng = Random(120435)
    configurations = [([near(x,0) for x in (0,2,2,0)],0,0),
                      ([near(x,0) for x in (0,2,9,0)],0,0)]
    for _ in range(200):
        configs = [near(Q(rng.randrange(10),10),Q(rng.randrange(4),10)) for _ in range(4)]
        configurations.append((configs,Q(rng.randrange(5),10),Q(rng.randrange(3),10)))
    counts = [0,0,0]
    for readings, drift, bias in configurations:
        exact = sharp_orientation_pair(readings, drift, bias)
        oracle = linear_oracle(readings, drift, bias)
        assert (exact is None) == (oracle is None)
        if exact is None:
            counts[0] += 1
            continue
        np.testing.assert_allclose([float(exact.lo),float(exact.hi)],oracle,atol=1e-9)
        basic = orientation_pair(*readings,drift,bias)
        assert basic.lo <= exact.lo <= exact.hi <= basic.hi
        counts[1] += 1
        counts[2] += basic != exact
    for slope,offset in product((0,1,-1),(0,2,-4)):
        p = [point(offset+i*slope+8*(i in (1,2))) for i in range(4)]
        assert sharp_orientation_pair(p, 0, 0) == point(8)
    conduction = conduction_power(point(".035"), point(".5"), point(".6"), point(12))
    assert Q(".01385") < conduction.lo <= conduction.hi < Q(".01386")
    print("Independent LP agreement over",len(configurations),"cases;",
          *counts,"(infeasible, feasible, strictly narrower than simple contrast)")


if __name__ == "__main__":
    main()
