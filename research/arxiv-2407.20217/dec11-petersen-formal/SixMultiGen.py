"""Generate finite witnesses. Lean checks every transition and survivor bound."""
from itertools import permutations,combinations,combinations_with_replacement
from pathlib import Path
import re
here = Path(__file__).resolve().parent
base = (here/'SixSimpleData.lean').read_text(encoding='utf-8').split('def rep :')[1].split('def profile')[0]
starts = [[(int(a),int(b)) for a,b in re.findall(r'\((\d),(\d)\)',row)] for row in base.splitlines() if '![(' in row]
assert len(starts)==9 and all(len(g)==11 for g in starts)
pairs = list(combinations(range(6),2))
def endpoint(v,p): return tuple(sorted((v[p[0]],v[p[1]])))
family = {11:starts}
transitions = {}
def pack(values,radix):
    return sum(x*radix**i for i,x in enumerate(values))

for q in range(10,4,-1):
    rows = family[q] = []
    choices = transitions[q] = []
    seen = {}
    for G in family[q+1]:
        for e in range(q+1):
            prefix = G[:e]+G[e+1:q+1]
            k = tuple(sorted(prefix))
            if k not in seen:
                j = len(rows)
                rows.append(list(k)+[p for p in pairs if p not in k][:11-q])
                for inv in permutations(range(6)):
                    source = tuple(sorted(endpoint(inv,p) for p in k))
                    v = tuple(inv.index(i) for i in range(6))
                    seen.setdefault(source,(j,v,inv))
            j,v,inv = seen[k]
            to = [rows[j].index(endpoint(v,p)) if i != e else 0 for i,p in enumerate(G[:q+1])]
            choices.append(j+32*(pack(v+inv,8)+8**12*pack(to,16)))

def masks(g):
    on=[sum(1<<s for s in range(2048) if (s>>(10-i)) & 1) for i in range(11)]
    hits=[(1<<2048)-1]+[0]*5
    for _ in range(5):
        for i,(a,b) in enumerate(g):
            hits[a]|=hits[b]&on[i]
            hits[b]|=hits[a]&on[i]
    result=hits[0]
    for h in hits[1:]: result &= h
    return result

def check_counts(g,q):
    w=masks(g)
    on=[sum(1<<s for s in range(2048) if (s>>(10-i))&1) for i in range(11)]
    states=[sum(1<<s for s in range(2048) if s.bit_count()==k) for k in range(5,9)]
    maxima=[0]*4
    for assignment in combinations_with_replacement(range(q),11-q):
        u=w
        for e,f in enumerate(assignment,q):
            u = (u&~on[e])|((u&on[f]|((u>>(1<<(10-f)))&~on[f]))<<(1<<(10-e))&on[e])
        maxima=[max(m,(mask & u).bit_count())for m,mask in zip(maxima,states)]
    return w,maxima

ns = 'OMA.S_arxiv_2407_20217.SixMulti'
def write(name,lines):
    (here/(name+'.lean')).write_text('\n'.join(lines)+'\n',encoding='utf-8',newline='\n')

def vec(values): return '!['+','.join(map(str,values))+']'
out=['import SixMultiData','','namespace '+ns,'open SixSimple','',
     'def size : ℕ → ℕ']
for q in sorted(family):
    out.append(f'  | {q} => {len(family[q])}')
out+=['  | _ => 0','','/-- The first q pairs form the support. The final links are placeholders. -/',
      'def base : ℕ → ℕ → Network','  | 11, s => rep (Fin.ofNat 9 s)']
for q in range(10,4,-1):
    out.append(f'  | {q}, s => (#[')
    out.append(',\n'.join('      '+vec(f'({i},{j})' for i,j in r)for r in family[q])+'] : Array Network)[s]?.getD (rep 0)')
out += ['  | _, _ => rep 0','','def baseWord : ℕ → ℕ → ℕ','  | 11, s => table (Fin.ofNat 9 s)']
for q in range(10,4,-1):
    data=[check_counts(g,q)for g in family[q]]
    worst=[max(a)for a in zip(*(m for w,m in data))]
    print(q,len(data),worst)
    assert all(a<=b for a,b in zip(worst,[210,363,309,163]))
    out += [f'  | {q}, s => (#[',',\n'.join('      '+hex(w)for w,m in data)+'] : Array ℕ)[s]?.getD 0']
out += ['  | _, _ => 0','','/-- Encodes the new row, both vertex maps and a transport for all retained support links. -/',
        'def certificate : ℕ → ℕ → ℕ → ℕ']
for q in range(10,4,-1):
    a=transitions[q]
    out += [f'  | {q}, s, e => (#[',',\n'.join('      '+','.join(map(str,a[i:i+5]))for i in range(0,len(a),5))+f'] : Array ℕ)[s*{q+1}+e]?.getD 0']
out += ['  | _, _, _ => 0','','end '+ns]
write('SixMultiFamily',out)

