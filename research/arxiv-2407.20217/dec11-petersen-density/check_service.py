"""Independently replay the service-rating and paired-maintenance examples."""
from fractions import Fraction as F

from check_importance import brute
from link_importance import evaluate
from planned_outages import outage_pairs
from planner import EDGES, layouts
from survival_spec import minimum_rating


if __name__ == "__main__":
    rows = [[F(1,2), F(3,4)], [], [F(5,6)], [], [], [F(0)], [], [],
            [F(1)], [], [], [], [F(2,3), F(4,5)], [], []]
    for (i,k),(j,h),value in outage_pairs(rows):
        physical = [row.copy() for row in rows]
        physical[i][k] = physical[j][h] = 0
        assert value == brute(physical)[0]
    for p in (0, 1, F(17,23)):
        assert minimum_rating(1,p,79)[0] == 0
    for tick in range(30):
        target = 1-(1-F(tick,29))**7
        assert minimum_rating(2,target,29)[0] == tick
    for sites in (3,4,5,6,7,8,9,10,16,33,121):
        assert minimum_rating(sites,0,9)[0] == 0
        assert minimum_rating(sites,1,9)[0] == 9
    tick, masks, below, achieved = minimum_rating(33,F(999,1000))
    assert tick == 994390 and masks == [3930] and below < F(999,1000) <= achieved
    # Compare the qualifying grid tick and its predecessor to the separate
    # physical-corridor calculation, which does not use deletion coefficients.
    for t,score in ((tick,achieved),(tick-1,below)):
        candidates = []
        for mask,_ in layouts(38):
            current = [[F(t,1_000_000)]*(2+((mask>>i)&1)) for i in range(len(EDGES))]
            candidates.append(evaluate(current)[0])
        assert score == max(candidates)
    print("Passed forced paired outages, two-site closed form, grid endpoints, and exact 38-link threshold.")
