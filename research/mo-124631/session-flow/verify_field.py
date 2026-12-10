"""Replay every feasibility and optimality certificate using Python's standard library."""
import json
from pathlib import Path


def check(data):
    decisions = {}
    for rec in data:
        p, cap = rec["processors"], rec["cap_minutes"]
        sample = rec["trace_jobs"]
        times = [(sec + 59)//60 for _, sec in sample]
        assert len(sample) == 32 and len({j for j, _ in sample}) == len(sample)
        assert all(60 <= sec <= 1800 for _, sec in sample)
        sessions = rec["sessions"]
        assert sorted(j for s in sessions for q in s for j in q) == list(range(len(times)))
        elapsed = 0
        for session in sessions:
            assert 1 <= len(session) <= p
            loads = [sum(times[j] for j in q) for q in session]
            assert all(0 < load <= cap for load in loads)
            elapsed += max(loads)
        # Independent direct prefix check, no sliding-window implementation.
        ordered = sorted(times, reverse=True)
        minimum_heights = [0]*len(times)
        for r, w in enumerate(ordered, 1):
            k = max(j for j in range(1,r+1) if sum(ordered[r-j:r]) <= cap)
            minimum_sessions = (r+p*k-1)//(p*k)
            for i in range(minimum_sessions):
                minimum_heights[i] = max(minimum_heights[i], w)
        lower = max(sum(minimum_heights), (sum(times)+p-1)//p)
        assert rec["lower"] == lower <= elapsed == rec["cost"]
        assert rec["singleton_cost"] == sum(sorted(times, reverse=True)[::p])
        key = rec["batch"], p
        assert key not in decisions
        decisions[key] = (lower, elapsed)
    assert set(decisions) == {(batch,p) for batch in range(1,5) for p in range(1,9)}
    for batch in range(1, 5):
        deadline = 30
        required = next(p for p in range(1, 9) if decisions[batch,p][1] <= deadline)
        assert all(decisions[batch,p][0] > deadline for p in range(1, required))
        print(f"Batch {batch}: exactly {required} processors needed for {deadline} minutes")
    matched = sum(lo == hi for lo,hi in decisions.values())
    print(f"{matched}/{len(decisions)} elapsed-time optima certified by integer inequalities")


if __name__ == "__main__":
    check(json.loads(Path(__file__).with_name("field.json").read_text()))
