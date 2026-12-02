"""Exact finite-alphabet least-squares sequence estimation for a real FIR channel."""
from itertools import product


def decode(observations, taps, alphabet, *, prehistory=None, circular=False):
    """Return (squared error, minimizing word). The first tap is the current symbol.

    Supply exact rational values for exact numerical costs. Prehistory lists the
    most recent earlier symbol first and defaults to zeros. Circular decoding
    tries all boundary memories and requires the final memory to equal the start.
    """
    taps = tuple(taps)
    alphabet = tuple(dict.fromkeys(alphabet))
    observations = tuple(observations)
    if not taps or not alphabet:
        raise ValueError("the filter and alphabet must be nonempty")
    depth = len(taps) - 1
    if prehistory is not None and circular:
        raise ValueError("choose a prescribed prehistory or a circular block")
    initial = (0,) * depth if prehistory is None else tuple(prehistory)
    if len(initial) != depth:
        raise ValueError("prehistory length must equal the filter memory")
    starts = product(alphabet, repeat=depth) if circular else (initial,)
    optimum = None
    for start in starts:
        costs = {start: 0}
        parents = []
        for y in observations:
            next_costs = {}
            layer = {}
            for memory, cost in costs.items():
                past = sum(h * v for h, v in zip(taps[1:], memory))
                for symbol in alphabet:
                    nxt = ((symbol,) + memory)[:depth]
                    value = cost + (y - taps[0]*symbol - past)**2
                    if nxt not in next_costs or value < next_costs[nxt]:
                        next_costs[nxt] = value
                        layer[nxt] = memory, symbol
            costs = next_costs
            parents.append(layer)
        if circular and start not in costs:
            continue
        state = start if circular else min(costs, key=costs.get)
        value = costs[state]
        if optimum is not None and optimum[0] <= value:
            continue
        word = []
        for layer in reversed(parents):
            state, symbol = layer[state]
            word.append(symbol)
        optimum = value, tuple(reversed(word))
    return optimum
