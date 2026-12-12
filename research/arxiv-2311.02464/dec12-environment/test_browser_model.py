"""Compare the embedded offline solver with Python Fraction arithmetic.

Run only with this project's unmodified HTML and Node.js installed.
"""
from pathlib import Path
from random import Random
from fractions import Fraction as Q
from subprocess import run
import json

from transect import Route
from planning import bands, maximum_after, grid_plan
from field_checks import Plan, design, load
from dataclasses import replace
from drift_threshold import critical

here = Path(__file__).resolve().parent
html = (here/'TransectPlanner.html').read_text(encoding='utf-8')
engine = html.split('<script>', 1)[1].split('const $=id=>', 1)[0]
driver = """
const cases=JSON.parse(require('node:fs').readFileSync(0,'utf8'));
const answers=cases.map(input=>{
  const q=makeRoute(input), a=analyze(q);
  const heights=[[],...q.sites.map(z=>[z]),q.sites].map(S=>a.score(S).h);
  const checks=parseOffers(q,input.offers), result=costOptions(q,a.regions,checks);
  const costs=result.best.slice(0,4).map(s=>s?s.price:null);
  return {heights,bands:a.regions,plan:a.success?a.plan:null,
          inputs:exportInputs(q,checks,1),costs,critical:firstRate(q)};
});
process.stdout.write(JSON.stringify(answers));
"""
rng = Random(402620)
def dec(i):
    return f"{i//100}.{i%100:02d}"


def case():
    n=rng.randint(2,8)
    length=rng.randint(50,3000)
    pts=sorted(rng.randint(0,length) for _ in range(n))
    rows=[]
    for i,p in enumerate(pts):
        step = 0 if i==0 else p-pts[i-1]
        rows.append([rng.randint(0,1200), rng.randint(0,p), rng.randint(p,length),
                     rng.randint(0,step), rng.randint(step,length)])
    offers=[]
    for j in range(rng.randint(2,14)):
        start=rng.randint(0,length)
        stop=rng.randint(start,min(length,start+length//5))
        offers.append(f"check {j},{dec(start)},{dec(stop)},{dec(rng.randint(0,500))},{dec(rng.randint(0,3000))}")
    return dict(rows='\n'.join(','.join(map(dec,row)) for row in rows), length=dec(length),
                offers='\n'.join(offers),drift=dec(rng.randint(0,120)),gap=dec(rng.randint(0,400)),
                ages=','.join(dec(rng.randint(0,600)) for _ in pts),
                rate=dec(rng.randint(1,250)), threshold=dec(rng.randint(10,1750)),
                follow=dec(rng.randint(0,500)), faults=rng.randrange(n),
                sites=','.join(map(dec,[0,length//3,(length*2)//3,length])),
                logged=rng.choice([True,False]))


def verify(data, answer):
    rows=[list(map(Q,line.split(','))) for line in data['rows'].splitlines()]
    steps=[(a,b) if data['logged'] else (0,data['length']) for *_,a,b in rows[1:]]
    rates=Q(data["drift"])
    times=list(map(Q,data["ages"].split(",")))
    corrected=[r[0]+rates*t for r,t in zip(rows,times)]
    q=Route(data['length'], data['rate'], corrected, [r[1:3] for r in rows], steps)
    breakpoint=critical(answer["inputs"])
    encoded=answer["critical"]
    assert breakpoint==(Q(*encoded) if encoded else None)
    problem=load(answer["inputs"])
    assert problem.route.__dict__==q.__dict__
    for losses,cost in enumerate(answer["costs"]):
        report=design(replace(problem,lost=losses))
        assert (report.cost*100 if isinstance(report,Plan) else None)==cost
    sites=list(map(Q,data['sites'].split(',')))
    h,f,u=Q(data['threshold']),data['faults'],Q(data['follow'])+rates*Q(data['gap'])
    sets=[[]]+[[z] for z in sites]+[sites]
    for subset,height in zip(sets,answer['heights'],strict=True):
        assert maximum_after(q,f,[(z,u) for z in subset]).peak*20000==height
    regions=[[a*q.rate*20000,b*q.rate*20000] for a,b in bands(q,h,f)]
    assert regions==answer['bands']
    plan=grid_plan(q,h,f,u,sites)
    if plan is None:
        assert answer['plan'] is None
    else:
        assert len(answer['plan'])==len(plan)
        follow=[(Q(z)/(20000*q.rate),u) for z in answer['plan']]
        assert maximum_after(q,f,follow).peak < h

cases=[case() for _ in range(100)]
outputs=json.loads(run(['node','-e',engine+driver],input=json.dumps(cases),
                       capture_output=True, check=True, text=True).stdout)
for data,answer in zip(cases,outputs,strict=True):
    verify(data,answer)
print("100 routes matched Python for 600 peak heights, 100 time breakpoints, 100 site maps, 100 plan sizes and 400 minimum costs.")
