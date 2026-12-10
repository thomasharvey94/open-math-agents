"""Two-sided finite-array information bounds for noisy observations of a thin Ising grid."""
from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, floor, prod

UNIT = 1 << 42


@lru_cache(maxsize=160000)
def log2_bounds(n):
    if n == 1:
        return 0, 0
    assert n > 1
    with localcontext() as ctx:
        ctx.prec = 48
        a, b = Decimal(n).ln(), Decimal(2).ln()
        lo = F(a.next_minus()) / F(b.next_plus())
        hi = F(a.next_plus()) / F(b.next_minus())
        return floor(lo * UNIT), ceil(hi * UNIT)


def weighted_entropy(weights):
    total = sum(weights)
    if not total:
        return 0, 0
    lo, hi = log2_bounds(total)
    lo, hi = total * lo, total * hi
    for w in weights:
        if w:
            low_log, high_log = log2_bounds(w)
            lo -= w * high_log
            hi -= w * low_log
    return lo, hi


def multiply(vector, matrix):
    return [sum(x * m for x, m in zip(vector, col)) for col in zip(*matrix)]


class Strip:
    def __init__(self, rows, width, bond, good=9, flip=1):
        """bond(row, column, vertical) gives the two integer agreement/disagreement weights."""
        assert rows > 0 and width > 0 and min(good, flip) >= 0 and good + flip > 0
        self.rows, self.width = rows, width
        states = range(1 << width)
        self.emit = [[good**(width-(x^y).bit_count()) * flip**(x^y).bit_count()
                      for x in states] for y in states]
        self.emission_mass = (good + flip)**width
        self.noise = tuple(F(t, UNIT*(good+flip)) for t in weighted_entropy((good,flip)))
        horizontal = [[prod(bond(r,c,False)[((x>>c)^(x>>(c+1)))&1]
                            for c in range(width-1)) for x in states] for r in range(rows)]
        self.matrix = [None]
        for r in range(1, rows):
            self.matrix.append([[horizontal[r][y] * prod(
                bond(r-1,c,True)[((x^y)>>c)&1] for c in range(width)) for y in states] for x in states])
        self.forward = [horizontal[0]]
        for mat in self.matrix[1:]:
            self.forward.append(multiply(self.forward[-1], mat))
        self.partition = sum(self.forward[-1])
        assert self.partition > 0
        self.backward = [[1 for _ in states] for _ in range(rows)]
        for r in range(rows-1,0,-1):
            self.backward[r-1] = [sum(z*b for z,b in zip(row,self.backward[r]))
                                  for row in self.matrix[r]]
        assert all(sum(x*y for x,y in zip(a,b)) == self.partition
                   for a,b in zip(self.forward,self.backward))

    def conditional(self, row, memory, reveal_separator):
        start = max(0, row-memory)
        if start and reveal_separator:
            contexts = [[mass * m for m in terms]
                        for mass,terms in zip(self.forward[start-1],self.matrix[start])]
        else:
            contexts = [self.forward[start]]
        for i in range(start, row):
            contexts = [multiply([v*e for v,e in zip(context, emission)], self.matrix[i+1])
                        for context in contexts for emission in self.emit]
        low = high = norm = 0
        for context in contexts:
            base = [v*b for v,b in zip(context,self.backward[row])]
            weights = [sum(x*y for x,y in zip(base,emission)) for emission in self.emit]
            a,b = weighted_entropy(weights)
            low += a
            high += b
            norm += sum(weights)
        assert norm == self.partition * self.emission_mass**(row-start+1)
        return F(low,UNIT*norm), F(high,UNIT*norm)

    def information(self, memory):
        assert memory >= 0
        low = sum(self.conditional(r,memory,True)[0] for r in range(self.rows))
        high = sum(self.conditional(r,memory,False)[1] for r in range(self.rows))
        n = self.rows*self.width
        return max(0, low-n*self.noise[1]), high-n*self.noise[0]


def model(frustrated):
    def bond(r, c, vertical):
        return (1,4) if frustrated and vertical and c % 2 else (4,1)
    return bond


def brute_check():
    rows,width=3,2
    n=rows*width
    for frustrated in [False, True]:
        bond = model(frustrated)
        strip = Strip(rows,width,bond)
        masses = []
        for x in range(1 << n):
            w = 1
            for r in range(rows):
                for c in range(width):
                    i = r*width+c
                    for vertical,j,exists in [(False,i+1,c+1<width),(True,i+width,r+1<rows)]:
                        if exists:
                            w *= bond(r,c,vertical)[((x>>i)^(x>>j))&1]
            masses.append(w)
        assert sum(masses) == strip.partition
        output = [sum(mass*9**(n-(x^y).bit_count()) for x,mass in enumerate(masses))
                  for y in range(1 << n)]
        lo,hi = [F(v,UNIT*sum(output)) for v in weighted_entropy(output)]
        lo -= n * strip.noise[1]
        hi -= n * strip.noise[0]
        for memory in range(rows):
            a,b = strip.information(memory)
            assert a <= hi and lo <= b
            if memory == rows-1:
                assert max(hi-lo,b-a) < F(1,10**9)


if __name__ == "__main__":
    brute_check()
    for frustrated in [False,True]:
        strip = Strip(24,3,model(frustrated))
        for memory in (0,1,2):
            lo,hi = strip.information(memory)
            n=strip.rows*strip.width
            print("frustrated",frustrated,"previous rows",memory,"millionths of a bit/site:",
                  floor(lo*10**6/n),ceil(hi*10**6/n), flush=True)
