from fractions import Fraction as Q
from itertools import product
from math import log2

def main():
    # Exponentiated objectives keep every comparison in exact rational arithmetic.
    n, budget, gain = 4, Q(4), Q(1, 2)
    equal = budget / n
    coupled = (1 + equal / (1 + gain * budget)) ** n
    diagonal = (1 + equal / (1 + gain * equal)) ** n
    naive = (1 + equal) ** n
    assert (coupled, diagonal, naive) == (Q(256, 81), Q(625, 81), Q(16))
    assert coupled < 4 < diagonal < naive  # target 2 bits/s/Hz
    def exact_gain(p):
        return (1 + p / (n * (1 + gain*p))) ** n

    assert exact_gain(Q(9)) < 4 < exact_gain(Q(10))
    tested = 0
    for ticks in product(range(9), repeat=n):
        x = [Q(t, 2) for t in ticks]
        if sum(x) > budget:
            continue
        trial = Q(1)
        for xi in x:
            trial *= 1 + xi / (1 + gain * sum(x))
        assert trial <= coupled
        tested += 1
    for title, value in (("Achievable optimum / coupled upper", coupled),
                         ("Best separable upper", diagonal), ("Question's upper", naive)):
        print(f"{title}: exp(rate) = {value}, {log2(float(value)):.6f} bits/s/Hz")
    print(f"Two bits/s/Hz exceeds the proven optimum. Cross-checked {tested} feasible allocations.")

if __name__ == "__main__":
    main()
