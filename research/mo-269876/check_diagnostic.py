"""Independent check of the completion counts by exhaustive short traces."""
from collections import Counter
from itertools import product
from diagnostic import number_of_trails, conditional_draw
from random import Random

def signature(path):
    return (path[0], path[-1], tuple(sorted(Counter(zip(path,path[1:])).items())))

rng=Random(269876)
groups=Counter(signature(path) for path in product(range(3), repeat=7))
for (s,t,terms),size in groups.items():
    c=Counter(dict(terms))
    assert number_of_trails(c,s,t)==size
    assert signature(conditional_draw(c,s,t,rng))==(s,t,terms)
assert number_of_trails({(0,0):1,(1,1):1},0,0)==0
assert number_of_trails({(0,1):1},0,0)==0
print(f"Matched exact counts for all {len(groups)} fibers of the 2187 seven-reading traces on three states.")
