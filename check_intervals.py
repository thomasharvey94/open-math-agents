"""Independent exact checks for scheduling loads with interval forecasts."""
from fractions import Fraction
from itertools import combinations, product
from random import Random


def score(values, signs, target):
    return abs(sum(value * sign for value, sign in zip(values, signs)) / len(values) - target)


def check(midpoints, radii, positive_slots, target):
    n = len(midpoints)
    uncertainty = sum(radii) / n
    vertices = list(product(*[(c - r, c + r) for c, r in zip(midpoints, radii)]))
    nominal = {}
    worst = {}
    for positive in combinations(range(n), positive_slots):
        signs = [1 if i in positive else -1 for i in range(n)]
        nominal[positive] = score(midpoints, signs, target)
        worst[positive] = max(score(vertex, signs, target) for vertex in vertices)
        assert worst[positive] == nominal[positive] + uncertainty

    def minimizers(scores):
        best = min(scores.values())
        return {s for s in scores if scores[s] == best}

    assert minimizers(worst) == minimizers(nominal)
    return min(nominal.values()), min(worst.values()), len(vertices) * len(nominal)


def grouped_scores(centers, sensitivities, groups, group_count, k, target):
    n = len(centers)
    nominal, worst = {}, {}
    shocks = list(product((-1, 1), repeat=group_count))
    for selected in combinations(range(n), k):
        signs = [1 if i in selected else -1 for i in range(n)]
        nominal[selected] = score(centers, signs, target)
        errors = []
        for shock in shocks:
            realized = [c + a * shock[g] for c, a, g in zip(centers, sensitivities, groups)]
            errors.append(score(realized, signs, target))
        worst[selected] = max(errors)
        exposures = [sum(s * a for s, a, g in zip(signs, sensitivities, groups) if g == j)
                     for j in range(group_count)]
        assert worst[selected] == nominal[selected] + sum(map(abs, exposures)) / Fraction(n)
    return nominal, worst, len(worst) * len(shocks)


if __name__ == "__main__":
    rng = Random(419714)
    evaluations = 0
    for n in range(1, 8):
        for positive_slots in range(n + 1):
            for _ in range(3):
                centers = [Fraction(rng.randrange(-12, 13), rng.randrange(1, 6)) for _ in range(n)]
                radii = [Fraction(rng.randrange(5), rng.randrange(1, 6)) for _ in range(n)]
                target = Fraction(rng.randrange(-8, 9), 3)
                evaluations += check(centers, radii, positive_slots, target)[2]

    centers = list(map(Fraction, [5, 6, 8, 9]))
    radii = list(map(Fraction, ["1", "1/2", "3/2", "1"]))
    nominal, robust, _ = check(centers, radii, 2, 0)
    assert (nominal, robust) == (0, 1)
    signs = [1, -1, -1, 1]
    for common_shift in [Fraction(-1), Fraction(0), Fraction(1)]:
        assert score([c + common_shift for c in centers], signs, 0) == 0
    print(f"105 exact instances, {evaluations} assignment/endpoint checks")
    print("Four-load example: nominal error 0, worst independent-interval error 1")
    print("Balanced signs cancel a shared additive forecast shift")

    grouped_evaluations = 0
    for n in range(1, 8):
        for k in range(n + 1):
            for group_count in range(1, 5):
                centers = [Fraction(rng.randrange(-9, 10), 3) for _ in range(n)]
                sensitivities = [Fraction(rng.randrange(-7, 8), 5) for _ in range(n)]
                groups = [rng.randrange(group_count) for _ in range(n)]
                _, _, count = grouped_scores(centers, sensitivities, groups, group_count, k, Fraction(1, 3))
                grouped_evaluations += count
    centers = list(map(Fraction, [8, 12, 9, 11]))
    nominal, worst, _ = grouped_scores(centers, [1]*4, [0, 0, 1, 1], 2, 2, 0)
    assert nominal[0, 1] == 0 and worst[0, 1] == 1
    assert nominal[0, 3] == worst[0, 3] == min(worst.values()) == Fraction(1, 2)
    assert {s for s in nominal if nominal[s] == 0}.isdisjoint(
        {s for s in worst if worst[s] == min(worst.values())})
    print(f"140 grouped forecast instances, {grouped_evaluations} assignment/shock checks")
    print("Two forecast sources: nominal winner has worst error 1; robust winner has worst error 1/2")
