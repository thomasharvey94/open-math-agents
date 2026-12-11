"""Compare pairs of planned outages in a fixed all-terminal network."""
import argparse
import json
from fractions import Fraction

from link_importance import evaluate
from planner import EDGES, layouts


def outage_pairs(rows):
    """Yield physical link locations and exact availability with both held down.

    Locations are (corridor index in planner.EDGES, zero-based in-corridor index).
    All other physical links retain their specified independent probabilities.
    """
    rows = [list(map(Fraction, row)) for row in rows]
    availability, influence = evaluate(rows)
    links = [(i, k) for i, row in enumerate(rows) for k in range(len(row))]
    for first, (i, k) in enumerate(links[:-1]):
        p = rows[i][k]
        one_down = availability - p * influence[i][k]
        rows[i][k] = 0
        checked, after_first = evaluate(rows)
        assert one_down == checked
        rows[i][k] = p
        for j, h in links[first + 1:]:
            yield (i, k), (j, h), one_down - rows[j][h] * after_first[j][h]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--file", help="JSON file of fifteen corridor probability arrays")
    group.add_argument("--example", action="store_true", help="Use the 33-site, 38-link example")
    args = parser.parse_args()
    if args.example:
        mask, _ = layouts(38)[0]
        rows = [[Fraction(19,20)] * (2 + ((mask >> i) & 1)) for i in range(15)]
    else:
        with open(args.file, encoding="utf-8") as source:
            rows = json.load(source, parse_float=Fraction)
    pairs = list(outage_pairs(rows))
    if not pairs:
        parser.error("Need at least two physical links for a paired outage.")
    best = max(v for _, _, v in pairs)
    positive = [v for _, _, v in pairs if v > 0]
    locations = {(EDGES[x[0]], EDGES[y[0]]) for x, y, v in pairs if v == best}
    print(f"Compared {len(pairs)} pairs; {sum(v == 0 for _, _, v in pairs)} always disconnect.")
    print(f"Best all-site availability: {best} ({float(best):.8%})")
    print("Best corridor pairs:", sorted(locations))
    print("Individual zero-based link locations attaining that availability:",
          [(x,y) for x,y,v in pairs if v == best])
    if positive:
        print("Lowest positive availability:", f"{float(min(positive)):.8%}")
