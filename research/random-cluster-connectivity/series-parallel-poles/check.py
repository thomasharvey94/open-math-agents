"""Exact, independent subset checks of the series lifting identity and examples."""
from fractions import Fraction as F
from itertools import combinations


def states(order, edges, q, forest=False):
    """All configurations, including parallel edges and discarded cycles for forests."""
    for mask in range(1 << len(edges)):
        block = list(range(order))
        activity = 1
        for index, (u, v, weight) in enumerate(edges):
            if (mask >> index) & 1:
                activity *= weight
                a, b = block[u], block[v]
                if a != b:
                    block = [a if label == b else label for label in block]
        count = len(set(block))
        if forest and mask.bit_count() != order - count:
            continue
        yield mask, block, activity if forest else activity * q**count


def masses(order, edges, q, pair, poles, forest=False):
    out = [0] * 4
    for _, b, weight in states(order, edges, q, forest):
        x = b[pair[0]] == b[pair[1]]
        y = b[poles[0]] == b[poles[1]]
        out[x + 2*y] += weight
    return out


def check_lifting():
    # The base includes two independent detours between the monitored poles.
    base = [(0, 2, 2), (2, 3, 3), (3, 1, 5), (0, 1, 7), (2, 1, 11)]
    edge = 1
    u, v, _ = base[edge]
    i, j = 13, 17
    expanded = base[:edge] + base[edge+1:] + [(u, 4, i), (4, v, j)]
    for q in (F(1, 11), F(2, 3), F(1), F(7, 3)):
        w0 = q+i+j
        smaller = list(base)
        smaller[edge] = (u, v, i*j/w0)
        for c in range(4):
            actual = masses(5, expanded, q, (4, c), (0, 1))
            predicted = [0] * 4
            for mask, block, w in states(4, smaller, q):
                left = block[u] == block[c]
                right = block[v] == block[c]
                y = block[0] == block[1]
                prob = (i*left + j*right + q*int(bool(mask & (1 << edge)))*left)/w0
                predicted[2*y] += w0*w*(1-prob)
                predicted[2*y+1] += w0*w*prob
            assert actual == predicted
    print('All four unnormalized event masses agree in 16 series-lifting tests.')


def strip_edges(n):
    return [(a, b, 1+(3*a+5*b) % 11) for a, b in combinations(range(n), 2)
            if b-a <= 2]


def check_strip():
    n = 9
    edges = strip_edges(n)
    # An integer accumulator clears the common q-denominator once for speed.
    q = F(1, 4)
    pq = list(combinations(range(n), 2))
    for forest in (False, True):
        table = [[0]*4 for _ in pq]
        cut = 4**n
        for _, block, w in states(n, edges, q, forest):
            w = int(w*cut)
            y = block[0] == block[1]
            for i, (a, b) in enumerate(pq):
                table[i][2*y + (block[a] == block[b])] += w
        for a,b,c,d in table:
            assert a*d > b*c
        a,b,c,d = table[pq.index((n-2, n-1))]
        total = a+b+c+d
        product = F((b+d)*(c+d), total**2)
        joint = F(d,total)
        print('forest' if forest else 'q=1/4', 'all 36 services passed;',
              'opposite-end product, joint:', str(product), str(joint))
    for n in range(4, 17):
        for a,b in combinations(range(n),2):
            remaining = [i for i in range(n) if i not in (a,b)]
            disconnected = any(v-u>2 for u,v in zip(remaining,remaining[1:]))
            assert disconnected == (a>0 and b<n-1 and b==a+1)
    print('All two-vertex separators agree with the strip formula for orders 4 to 16.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions when replaying the certificate.')
    check_lifting()
    check_strip()
