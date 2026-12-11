"""Emit verifiable orbit representatives and relabelings for K6 minus four edges."""
from itertools import combinations, permutations
from pathlib import Path

pairs = list(combinations(range(6), 2))
masks = sorted(sum(1 << i for i in absent) for absent in combinations(range(15),4))
certificates = {}
reps = []
def pack(numbers,base):
    return sum(value * base**i for i,value in enumerate(numbers))

for mask in masks:
    if mask in certificates:
        continue
    rid = len(reps)
    rep = [pair for k,pair in enumerate(pairs) if mask >> k & 1 == 0]
    reps.append(rep)
    for v in permutations(range(6)):
        absent = [pairs.index(tuple(sorted((v[a],v[b])))) for k,(a,b) in enumerate(pairs) if mask>>k & 1]
        inverse = [v.index(i) for i in range(6)]
        candidate = pack(sorted(absent),16) + 16**4 * (rid + 16 * pack(v+tuple(inverse),8))
        certificates.setdefault(sum(1<<i for i in absent),candidate)

assert len(certificates) == 1365
def vector(xs):
    return '![' + ','.join(map(str,xs)) + ']'

def histogram(rep):
    counts = [0]*12
    for mask in range(2048):
        seen = {0}
        for _ in range(5):
            for i,(a,b) in enumerate(rep):
                if mask>>i & 1 and (a in seen or b in seen):
                    seen.update((a,b))
        if len(seen)==6:
            counts[mask.bit_count()]+=1
    return counts

rows = []
for rep in reps:
    row = histogram(rep)
    rows.append(row)
    print(len(rows)-1,[p for p in pairs if p not in rep],row)
data = ['import NetworkStatement', '', 'namespace OMA.S_arxiv_2407_20217.SixSimple','',
        'abbrev Shape := Fin ' + str(len(reps)),
        'def kind (p : Fin 6 × Fin 6) : Fin 15 :=',
        '  (' + vector([vector([pairs.index(tuple(sorted((i,j)))) if i!=j else 0 for j in range(6)]) for i in range(6)]) + ' : Fin 6 → Fin 6 → Fin 15) p.1 p.2',
        '', 'def rep : Shape → MultiGraph 6 11 := ![']
data.append(',\n'.join('  '+vector([f'({a},{b})' for a,b in rep]) for rep in reps)+']')
data += ['', 'def profile : Shape → List ℕ := ![', ',\n'.join('  '+str(row) for row in rows)+']', '',
         '/-- Each certificate stores four omitted pairs, a shape, and a permutation with its inverse. -/',
         'def packed : Array ℕ := #[']
data.append(',\n'.join('  '+','.join(str(certificates[k]) for k in masks[i:i+6]) for i in range(0,len(masks),6))+']')
data += ['', 'end OMA.S_arxiv_2407_20217.SixSimple', '']
Path(__file__).with_suffix('.lean').write_text('\n'.join(data),encoding='utf-8',newline='\n')
