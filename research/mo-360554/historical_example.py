"""Replay a conditional longest-gap test on the R boot coal data."""
import argparse
import csv
import hashlib
import io
from fractions import Fraction
from pathlib import Path
from urllib.request import urlopen

from general.poisson_scan import conditional_hit_probability


SOURCE = "https://vincentarelbundock.github.io/Rdatasets/csv/boot/coal.csv"
SHA256 = "8c8c9f98dca57efc85c8a2e6d73a19f414fcc5e6ece32b1135e95dd176e422f8"


def replay(raw):
    if hashlib.sha256(raw).hexdigest() != SHA256:
        raise ValueError("The CSV differs from the source version used in this calculation")
    dates = sorted(Fraction(row["date"]) for row in csv.DictReader(io.StringIO(raw.decode("utf-8"))))
    start, end = 1860, 1960
    inside = [date for date in dates if start <= date < end]
    edges = [start, *inside, end]
    gap, left, right = max((r-l, l, r) for l, r in zip(edges, edges[1:]))
    print(f"{len(inside)} recorded events; largest gap {float(gap):.8f} years")
    print(f"Endpoints on reported decimal-year scale: {float(left):.8f}, {float(right):.8f}")
    for label, delta in [("reported gap", 0), ("gap + two days", Fraction(2,365)),
                         ("gap - two days", -Fraction(2,365))]:
        probability = conditional_hit_probability(end-start, gap + delta, 0, len(inside))
        print(f"{label}: conditional tail probability {float(probability):.10f}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    data = parser.add_mutually_exclusive_group(required=True)
    data.add_argument("--csv", type=Path, help="local copy of the reference CSV")
    data.add_argument("--fetch", action="store_true", help="read the reference CSV from Rdatasets")
    args = parser.parse_args()
    if args.fetch:
        with urlopen(SOURCE, timeout=20) as response:
            replay(response.read())
    else:
        replay(args.csv.read_bytes())
