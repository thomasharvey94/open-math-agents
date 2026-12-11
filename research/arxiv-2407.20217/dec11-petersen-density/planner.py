"""Select a balanced Petersen layout from the certified table using exact input."""
import argparse
import json
from fractions import Fraction
from math import comb
from pathlib import Path


EDGES = [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),
         (3,8),(4,9),(5,7),(5,8),(6,8),(6,9),(7,9)]


def layouts(m):
    if m < 15:
        raise ValueError('Use at least 15 links')
    q,r = divmod(m,15)
    data = json.loads(Path(__file__).with_name('frontier.json').read_text())
    return [(row['mask'],tuple(sum(v*comb(q-1,j) for j,v in enumerate(level))
                               for level in row['newton'])) for row in data[r]]


def switches(m):
    rows = layouts(m)
    if len(rows) == 1:
        return None
    _, low = rows[1]
    _, high = rows[0]
    diff = [a-b for a,b in zip(high,low)]
    if diff[-1] >= 0:
        assert min(diff) >= 0
        return None
    assert min(diff[:-1]) >= 0 and diff[3] > 0
    def winner(p):
        return sum(v*(1-p)**(k-3)*p**(6-k) for k,v in enumerate(diff) if v)
    a,b = Fraction(0),Fraction(1)
    for _ in range(48):
        mid = (a+b)/2
        if winner(mid) > 0:
            b = mid
        else:
            a = mid
    assert winner(a) <= 0 <= winner(b)
    return a,b


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('links',type=int)
    parser.add_argument('survival',type=Fraction, help='Individual independent survival probability')
    args = parser.parse_args()
    m,p = args.links,args.survival
    if m < 15 or not 0 < p < 1:
        parser.error('Use at least 15 links and survival strictly between 0 and 1')
    rows = layouts(m)
    def score(row):
        # p^(m-6) is a positive common factor and cancels from the decision.
        return sum(v*p**(6-k)*(1-p)**k for k,v in enumerate(row[1]))
    best = max(map(score,rows))
    for mask,counts in rows:
        if score((mask,counts)) == best:
            print('Representative mask:',mask,'connectivity counts:',counts)
            print('Long corridors:', [e for i,e in enumerate(EDGES) if (mask>>i)&1],
                  'all remaining corridors have length',m//15)
    threshold = switches(m)
    if threshold:
        print('Survival switch in certified interval:', *(str(x) for x in threshold))
        print('Approximate threshold:',float(sum(threshold)/2))
