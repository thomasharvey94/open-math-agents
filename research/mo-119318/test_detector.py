from fractions import Fraction
from itertools import product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from detector import design


def test():
    rng = Random(356)
    for _ in range(300):
        n = rng.randrange(2,11)
        p = [rng.randrange(9) for _ in range(n)]
        q = [rng.randrange(9) for _ in range(n)]
        p[0] += 1
        q[-1] += 1
        eps = Fraction(rng.randrange(1,15),15)
        result = design(p,q,eps)
        candidates = []
        for flags in product((0,1),repeat=n):
            mass = Fraction(sum(a*b for a,b in zip(flags,q)),sum(q))
            if mass<eps:
                candidates.append((Fraction(sum(a*b for a,b in zip(flags,p)),sum(p)),-mass))
        assert max(candidates)==(result.power,-result.false_probability)
        assert result.prefix_power<=result.power<=result.upper_power<=result.relaxed_supremum
    boundary = design((1,1),(1,1),Fraction(1,2))
    assert boundary.power==0 and boundary.relaxed_supremum==Fraction(1,2)
    sharp = design((5,3,3),(3,2,2),Fraction(9,14))
    assert sharp.accepted==(1,2) and sharp.power==Fraction(6,11)
    assert sharp.prefix_power==Fraction(5,11) and sharp.upper_power==Fraction(13,22)
    assert design((8,0),(0,8),Fraction(1,100)).power==1
    print("300 exhaustive finite-law comparisons and strict-budget edge cases passed.")


if __name__=='__main__':
    test()
