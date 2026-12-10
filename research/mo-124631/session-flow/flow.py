"""Synchronized session scheduling for integer reservation lengths."""
from collections import defaultdict

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix


def schedule(durations, processors, cap, *, time_limit=20):
    """Return a feasible job-index schedule, its cost and analytic lower bound."""
    if type(processors) is not int or processors < 1 or type(cap) is not int or cap < 0:
        raise ValueError("invalid processor count or session cap")
    if any(type(w) is not int or not 0 <= w <= cap for w in durations):
        raise ValueError("durations must be integer ticks between zero and the cap")
    jobs = defaultdict(list)
    for i, w in enumerate(durations):
        jobs[w].append(i)
    zeros = jobs.pop(0, [])
    if not jobs:
        return {"sessions": [[zeros]] if zeros else [], "cost": 0, "lower": 0,
                "arcs": 0, "variables": 0, "solver_optimal": True}
    sizes = sorted(jobs)
    n = sum(map(len, jobs.values()))
    # Include only reachable prefix loads. Every used edge increments the load.
    reached = {0}
    edges = []
    for h in range(cap):
        if h in reached:
            for w in sizes:
                if h + w > cap:
                    break
                reached.add(h + w)
                edges.append((h, w))
    heights = sorted(reached - {0})
    H = len(heights)
    index = {v: i for i, v in enumerate(heights)}
    item_index = {w: i for i, w in enumerate(sizes)}
    E = len(edges)
    cols = E + 3*H
    # x_e, exits at height, cumulative exits, sessions reaching height.
    coefficients = []
    row = []
    col = []
    def entry(r, c, value):
        row.append(r)
        col.append(c)
        coefficients.append(value)

    for e, (h, w) in enumerate(edges):
        if h:
            entry(index[h], e, -1)
        entry(index[h+w], e, 1)
        entry(3*H + item_index[w], e, 1)
    cost_vector = np.zeros(cols)
    earlier = 0
    for i, h in enumerate(heights):
        entry(i, E+i, -1)
        entry(H+i, E+i, 1)
        entry(H+i, E+H+i, -1)
        if i+1 < H:
            entry(H+i, E+H+i+1, 1)
        entry(2*H+i, E+H+i, -1)
        entry(2*H+i, E+2*H+i, processors)
        cost_vector[E+2*H+i] = h-earlier
        earlier = h
    counts = [len(jobs[w]) for w in sizes]
    lower = np.r_[np.zeros(3*H), counts]
    upper = np.r_[np.zeros(2*H), np.full(H, np.inf), counts]
    matrix = coo_matrix((coefficients, (row, col)), shape=(len(lower), cols)).tocsc()
    result = milp(cost_vector, integrality=np.ones(cols), bounds=Bounds(0,n),
                  constraints=LinearConstraint(matrix, lower, upper),
                  options={"time_limit": time_limit, "mip_rel_gap": 0})

    def groups(queues):
        queues = sorted(queues, key=lambda q: sum(durations[j] for j in q), reverse=True)
        return [queues[i:i+processors] for i in range(0, len(queues), processors)]

    def elapsed(sessions):
        return sum(max(sum(durations[j] for j in q) for q in s) for s in sessions)

    singleton = groups([[j] for js in jobs.values() for j in js])
    schedules = [singleton]
    if result.x is not None:
        values = np.rint(result.x).astype(np.int64)
        totals = matrix @ values
        if (np.any(values < 0) or np.any(values > n) or
                np.any(totals < lower) or np.any(totals > upper)):
            raise ArithmeticError("proposed integer flow failed verification")
        active = defaultdict(list)
        for (h, w), copies in zip(edges, values[:E]):
            active[h].extend([w]*int(copies))
        queues = []
        while active[0]:
            h, q = 0, []
            while active[h]:
                w = active[h].pop()
                q.append(jobs[w].pop())
                h += w
            queues.append(q)
        if any(active.values()) or any(jobs.values()):
            raise ArithmeticError("flow decomposition left jobs or edges")
        schedules.append(groups(queues))
    best = min(schedules, key=elapsed)
    best[0][0].extend(zeros)
    verify(durations, processors, cap, best)
    bound = packing_lower_bound(durations, processors, cap)
    return {"sessions": best, "cost": elapsed(best), "lower": bound, "arcs": E,
            "variables": cols, "solver_optimal": bool(result.success),
            "singleton_cost": elapsed(singleton)}


def packing_lower_bound(durations, processors, cap):
    ordered = sorted((v for v in durations if v), reverse=True)
    # For the first r jobs, the longest suffix fitting the cap bounds how
    # many may share a queue. Its left endpoint is monotone.
    left = workload = lower = required_sessions = 0
    for r, w in enumerate(ordered, start=1):
        workload += w
        while workload > cap:
            workload -= ordered[left]
            left += 1
        slots = processors*(r-left)
        required_sessions = max(required_sessions, (r+slots-1)//slots)
        next_w = ordered[r] if r < len(ordered) else 0
        lower += (w-next_w)*required_sessions
    return max(lower, (sum(durations)+processors-1)//processors)


def verify(durations, processors, cap, sessions):
    if sorted(j for s in sessions for q in s for j in q) != list(range(len(durations))):
        raise ValueError("job coverage differs from the input")
    for s in sessions:
        if not 1 <= len(s) <= processors or any(not q for q in s):
            raise ValueError("invalid number of queues")
        if any(sum(durations[j] for j in q) > cap for q in s):
            raise ValueError("queue exceeds cap")
