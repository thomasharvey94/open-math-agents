"""Location-specific feasibility and follow-up planning for transect.Route."""

from fractions import Fraction as Q
from itertools import combinations
from transect import rational, check


def _trials(q, height, faults, start, end):
    for cut in range(len(q.cap)):
        _, bad = q._cover(cut, height, limits=(start, end))
        if len(bad) <= faults:
            w = q._spike(cut, height, bad, limits=(start, end))
            w.verify(q, height, faults)
            check(start <= w.location <= end, "Spike outside the requested search interval")
            return w
    return None


def locate(q, height, faults, follow_up=()):
    """Return a witness if the new trusted caps still allow the target height."""
    h = rational(height)
    check(h >= 0 and type(faults) is int and faults >= 0, "Invalid threshold or budget")
    trusted = sorted((rational(x), rational(u)) for x, u in follow_up)
    check(all(0 <= x <= q.length and u >= 0 for x, u in trusted), "Invalid follow-up")
    # Split trusted sites around the peak. For a fixed split they constrain
    # the peak to one closed interval. No new trusted reading may be discarded.
    for k in range(len(trusted)+1):
        a = max([Q(0)] + [x + (h-u)/q.rate for x,u in trusted[:k]])
        b = min([q.length] + [x - (h-u)/q.rate for x,u in trusted[k:]])
        if a <= b:
            w = _trials(q, h, faults, a, b)
            if w is not None:
                check(all(w.field(q, x) <= u for x, u in trusted), "Trusted cap violated")
                return w
    return None


def maximum_after(q, faults, follow_up):
    """Exact worst-case peak conditional on caps at known follow-up locations."""
    check(type(faults) is int and 0 <= faults < len(q.indices), "Invalid fault budget")
    trusted = [(rational(x), rational(u)) for x, u in follow_up]
    hs = {Q(0)}
    for i in q.indices:
        hs.add(q.cap[i] + q.rate*(q.length+q.d[i][0]))
        hs.add(q.cap[i] + q.rate*q.d[0][i])
        for j in range(i+1, len(q.cap)):
            hs.add((q.cap[i] + q.cap[j] + q.rate*q.d[i][j])/2)
        for x, u in trusted:
            hs.add((q.cap[i] + u + q.rate*(x+q.d[i][0]))/2)
            hs.add((q.cap[i] + u + q.rate*(q.d[0][i]-x))/2)
    for x, u in trusted:
        hs.update([u+q.rate*x, u+q.rate*(q.length-x)])
        for y, v in trusted:
            hs.add((u+v+q.rate*abs(y-x))/2)
    hs = sorted(h for h in hs if h >= 0)
    lo, hi = 0, len(hs)
    while lo+1 < hi:
        mid = (lo+hi)//2
        if locate(q, hs[mid], faults, trusted) is not None:
            lo = mid
        else:
            hi = mid
    return locate(q, hs[lo], faults, trusted)


def bands(q, height, faults):
    """Closed intervals containing exactly the possible threshold locations."""
    h = rational(height)
    check(h >= 0 and type(faults) is int and faults >= 0, "Invalid threshold or budget")
    xs = {Q(0), q.length}
    for i in q.indices:
        r = (h - q.cap[i])/q.rate
        xs.update([-q.d[i][0] + r, q.d[0][i] - r])
    xs = sorted(x for x in xs if 0 <= x <= q.length)
    out = []
    for k, a in enumerate(xs):
        at = _trials(q, h, faults, a, a) is not None
        right = False
        if k + 1 < len(xs):
            mid = (a + xs[k+1])/2
            right = _trials(q, h, faults, mid, mid) is not None
        if right:
            check(at, "Possible regions must be closed")
        if at:
            b = xs[k+1] if right else a
            if out and out[-1][1] == a:
                out[-1] = (out[-1][0], b)
            else:
                out.append((a, b))
    return out


def grid_plan(q, height, faults, cap, sites):
    """Minimum count of trusted sites for strict exclusion, or None if impossible.

    All follow-up sites must return upper caps at most cap. The sites are
    chosen before those readings are known.
    """
    h, cap = rational(height), rational(cap)
    check(cap >= 0, "Invalid follow-up cap")
    sites = sorted(set(map(rational, sites)))
    check(all(0 <= x <= q.length for x in sites), "Site outside route")
    rho = (h-cap)/q.rate
    out = []
    for a, b in bands(q, height, faults):
        if out and out[-1]+rho > a:
            a = out[-1]+rho
        while a <= b:
            choices = [z for z in sites if abs(z-a) < rho]
            if not choices:
                return None
            z = max(choices)
            out.append(z)
            a = z+rho
    check(locate(q, h, faults, [(x, cap) for x in out]) is None, "Plan did not exclude the peak")
    return out


def recommended(q, height, faults, cap, sites):
    """Choose a minimum-size successful plan and minimize its final worst case.

    For small candidate sets only. Within the chosen set, take the site giving
    the largest immediate reduction first, breaking ties toward the origin.
    """
    h, cap = rational(height), rational(cap)
    sites = sorted(set(map(rational, sites)))
    check(len(sites) <= 10, "Use grid_plan for more than ten sites")
    feasible = grid_plan(q, h, faults, cap, sites)
    if feasible is None:
        return None
    def peak(subset):
        return maximum_after(q, faults, [(z, cap) for z in subset]).peak
    _, best = min((peak(s), s) for s in combinations(sites, len(feasible)))
    order = []
    while len(order) < len(best):
        _, z = min((peak(order + [x]), x) for x in best if x not in order)
        order.append(z)
    return order
