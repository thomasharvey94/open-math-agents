"""Exact deterministic detector for a quantized receiver with a strict alarm budget."""
from dataclasses import dataclass
from fractions import Fraction
from operator import index


@dataclass(frozen=True)
class Detection:
    accepted: tuple
    false_probability: Fraction
    power: Fraction
    prefix_power: Fraction
    upper_power: Fraction
    relaxed_supremum: Fraction
    crossing_bin: int | None
    slope: Fraction
    capacity: int
    peak_frontier: int


def _relax(signal, background, ordering, budget):
    remaining = Fraction(budget)
    benefit = 0
    for j in ordering:
        if background[j] <= remaining:
            remaining -= background[j]
            benefit += signal[j]
        else:
            slope = Fraction(signal[j],background[j])
            return benefit, benefit+slope*remaining, j, slope
    return benefit, Fraction(benefit), None, Fraction(0)


def design(signal, background, epsilon):
    """Optimize empirical or model power among all deterministic subsets.

    The histograms are nonnegative integer masses. Either histogram can be
    rescaled independently without changing its probability law. Pass a Fraction
    or a decimal string for an exactly specified real-world budget.
    """
    signal = tuple(map(index,signal))
    background = tuple(map(index,background))
    epsilon = Fraction(epsilon)
    if len(signal)!=len(background) or not signal or min(signal+background)<0:
        raise ValueError("supply two equally sized nonnegative histograms")
    total_s,total_b = sum(signal),sum(background)
    if not total_s or not total_b or not 0<epsilon<=1:
        raise ValueError("both laws must have positive mass and 0 < epsilon <= 1")
    budget = total_b*epsilon
    capacity = (budget.numerator-1)//budget.denominator
    # frontier[c] stores maximum signal mass at cost c and an accepted-bin mask.
    frontier = {0:(0,0)}
    peak = 1
    for j,(gain,cost) in enumerate(zip(signal,background)):
        if gain==0 or cost>capacity:
            continue
        candidates = dict(frontier)
        for spent,(previous,mask) in frontier.items():
            more = spent+cost
            if more<=capacity and previous+gain>candidates.get(more,(-1,0))[0]:
                candidates[more] = (previous+gain,mask|(1<<j))
        best = -1
        frontier = {}
        for spent,choice in sorted(candidates.items()):
            if choice[0]>best:
                best = choice[0]
                frontier[spent] = choice
        peak = max(peak,len(frontier))
    spent = max(frontier)
    gain,mask = frontier[spent]
    accepted = tuple(j for j in range(len(signal)) if mask&(1<<j))
    order = sorted(range(len(signal)),
                   key=lambda j:(background[j]==0,
                                 Fraction(signal[j],background[j] or 1),-j),reverse=True)
    prefix,upper,j,k = _relax(signal,background,order,capacity)
    _,supremum,_,_ = _relax(signal,background,order,budget)
    dual = k*capacity + sum(max(0,a-k*b) for a,b in zip(signal,background))
    assert dual==upper and prefix<=gain<=upper<=supremum
    assert sum(signal[j] for j in accepted)==gain
    assert sum(background[j] for j in accepted)==spent<budget
    return Detection(accepted,Fraction(spent,total_b),Fraction(gain,total_s),
                     Fraction(prefix,total_s),upper/total_s,supremum/total_s,
                     j,k,capacity,peak)
