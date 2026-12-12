"""Assemble the portable HTML application from exact study outputs."""
from fractions import Fraction as Q
from pathlib import Path
import json,csv,sys
here=Path(__file__).resolve().parent
base=here.parent
def read(name):
    return json.loads((base/name).read_text(encoding='utf8'))
mri=read('dec12-mri/phantom.json')
ct=read('dec12-projection/projection.json')
out=[]
energy_root=base if (base/'dec12-energy-sprint').is_dir() else base/'arxiv-2611.18946'
days=[]
for fname in ['reserve.csv','refill.csv']:
    with (energy_root/'dec12-energy-sprint'/fname).open() as f:
        rows=list(csv.DictReader(f))
    dates=[r['date'] for r in rows]
    assert len(dates)==256 and (not days or dates==days)
    days=dates
    current=[]
    for prefix in ['half','reserve','retarget']:
        data=[[Q(row[prefix+'_'+s]) for s in ('target','peak','miss_slots','loss')] for row in rows]
        assert all((v[1]>v[0])==bool(v[2]) for v in data)
        result={'max':float(max(x[1] for x in data)),'loss':float(sum(x[3] for x in data)),
                'misses':sum(bool(x[2]) for x in data),'slots':int(sum(x[2] for x in data))}
        print(fname,prefix,result)
        result['values']=[[round(float(x[0]),8),round(float(x[1]),8),int(x[2])] for x in data]
        current.append(result)
    out.append(current)
payload=json.dumps(dict(energy=out,mri=mri,ct=ct,days=days),separators=(',',':')).replace('<',r'\u003c')
page=(here/'study.template').read_text(encoding='utf8').replace('__DATA__',payload)
path=here/'lab.html'
if '--verify' in sys.argv:
    assert path.read_text(encoding='utf8')==page
else:
    path.write_bytes(page.encode('utf8'))
