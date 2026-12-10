"""Cross-check the integer model and generate independently checkable schedules."""
import argparse
from functools import cache
import gzip
import hashlib
from itertools import combinations_with_replacement
import json
from pathlib import Path

from flow import schedule, verify

HERE = Path(__file__).resolve().parent
TRACE_SHA = "5589ae9b2fb78e3bf92de097497cf33a91607de1ad54563e43533f7827597f29"


def subset_optimum(jobs, p, cap):
    """Direct enumeration of one-session allocations and then session partitions."""
    amounts = [sum(w for j, w in enumerate(jobs) if mask >> j & 1)
               for mask in range(1 << len(jobs))]
    def subsets(mask):
        sub = mask
        while sub:
            yield sub
            sub = (sub-1) & mask
    @cache
    def wave(mask, cores):
        if cores == 1 or not mask:
            return amounts[mask]
        return min(max(amounts[s], wave(mask ^ s, cores-1)) for s in subsets(mask))
    @cache
    def total(mask):
        if not mask:
            return 0
        return min(wave(s, p) + total(mask ^ s) for s in subsets(mask)
                   if wave(s, p) <= cap and s & (mask & -mask))
    return total(len(amounts)-1)


def test():
    trials = 0
    for length in range(5):
        for jobs in combinations_with_replacement(range(4), length):
            for p in (1, 2, 3):
                cap = max(max(jobs, default=0), 3)
                result = schedule(jobs, p, cap)
                assert result["lower"] <= result["cost"] == subset_optimum(jobs, p, cap)
                trials += 1
    for jobs, p, cap in [([3,3,2,2,2],2,3),([9,8,7,5,4,3,2,2,1],3,10),
                          ([4,3,1],2,4),([6,5,4,4,3,2,2,1],3,8)]:
        result = schedule(jobs, p, cap)
        assert result["lower"] <= result["cost"] == subset_optimum(jobs, p, cap)
        trials += 1
    print(f"{trials} comparisons with independent exhaustive optimization passed")


def field(trace):
    assert hashlib.sha256(trace.read_bytes()).hexdigest() == TRACE_SHA
    with gzip.open(trace, "rt") as f:
        rows = [line.split() for line in f if line.strip() and not line.startswith(";")]
    candidates = [(int(r[0]), int(r[3])) for r in rows
                  if int(r[4]) == 1 and 60 <= int(r[3]) <= 1800]
    records = []
    for batch in range(4):
        sample = candidates[32*batch:32*(batch+1)]
        times = [(seconds+59)//60 for _, seconds in sample]
        for p in range(1, 9):
            result = schedule(times, p, 30, time_limit=15)
            verify(times, p, 30, result["sessions"])
            records.append({"batch":batch+1, "processors":p, "cap_minutes":30,
                            "trace_jobs":sample, **result})
            print(batch+1, p, result["lower"], result["cost"], result["singleton_cost"],
                  result["solver_optimal"], flush=True)
    (HERE/"field.json").write_text("[\n" + ",\n".join(json.dumps(r) for r in records) + "\n]\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--trace", type=Path)
    args = parser.parse_args()
    if args.trace:
        field(args.trace)
    else:
        test()
