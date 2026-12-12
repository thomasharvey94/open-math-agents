"""Historical replay for the UK Department for Education. See sanctuary.md.

The source file is optional. Supply --source dfe-june.csv to check the
derived interval data directly against the published copy. No network calls.
"""
import argparse
import csv
from datetime import date,datetime,timedelta
from fractions import Fraction as F
from hashlib import sha256
import io
import json
from pathlib import Path
from statistics import median

from capacity import design
from dispatch import Plant,minimum
from guard import replay

HERE=Path(__file__).resolve().parent
SOURCE="https://assets.publishing.service.gov.uk/government/uploads/system/uploads/attachment_data/file/446323/Real_Time_Energy_Data_June_2015.csv"
SHA="d701bf59ebb4cb248fee172636b02e4bfecbf58e8e40a369651ecfdcf299a757"
DAYS=[date(2015,6,1)+timedelta(days=i) for i in range(28) if i%7<5]
SLOTS=[f"{t//2:02}:{30*(t%2):02}" for t in range(48)]


def source_data(path):
    data=path.read_bytes()
    if sha256(data).hexdigest()!=SHA:
        raise ValueError("Original source hash differs.")
    rows=csv.reader(io.StringIO(data.decode("latin1")))
    if next(rows)[4:52]!=SLOTS:
        raise ValueError("Unexpected interval labels.")
    result={}
    errors=[]
    for row in rows:
        if row[:3]!=["Sanctuary Buildings","Total Grid Electricity - SB","kWh"]:
            continue
        day=datetime.strptime(row[3],"%d/%m/%Y %H:%M").date()
        if day not in DAYS:
            continue
        if day in result or len(row)!=53:
            raise ValueError("Duplicate date or wrong interval count.")
        kWh=tuple(map(F,row[4:52]))
        if min(kWh)<0:
            raise ValueError("Negative grid imports.")
        result[day]=tuple(2*v for v in kWh)
        errors.append(abs(sum(kWh)-F(row[52])))
    if sorted(result)!=DAYS:
        raise ValueError("Missing selected day.")
    print("Maximum difference from daily total (kWh)",float(max(errors)))
    return result


def dump_csv(days):
    buf=io.StringIO()
    writer=csv.writer(buf,lineterminator="\n")
    writer.writerow(["date",*SLOTS])
    for day in DAYS:
        writer.writerow([day.isoformat(),*(f"{float(v):.2f}" for v in days[day])])
    return buf.getvalue()


def read_csv(path):
    with path.open(encoding="utf8") as f:
        rows=csv.reader(f)
        if next(rows)!=["date",*SLOTS]:
            raise ValueError("Unexpected interval labels.")
        pairs=[(date.fromisoformat(r[0]),tuple(map(F,r[1:]))) for r in rows]
    if [k for k,_ in pairs]!=DAYS or any(len(d)!=48 or min(d)<0 for _,d in pairs):
        raise ValueError("Incomplete readings.")
    return dict(pairs)


def prepare(days,margin=F(),initial=F(100)):
    history=[days[d] for d in DAYS[:15]]
    central=tuple(map(median,zip(*history)))
    upper=tuple((1+margin)*max(slot) for slot in zip(*history))
    return Plant(F(200),F(100),F(100),F(initial),central,(F(),)*48,upper,(F(1,2),)*48,F(9,10),F(9,10))


def trial(days,margin=F(),initial=F(100)):
    model=prepare(days,margin,initial)
    cap=minimum(model)[0]
    results=[]
    for date_ in DAYS[15:]:
        loads=days[date_]
        run=replay(model,cap,loads)
        full=replay(model,cap,loads,spare=False)
        results.append(dict(date=date_.isoformat(),original_kW=max(loads),
                            miss_count=sum(x>0 for x in run["excess_load_kW"]),
                            miss_kW=max(run["excess_load_kW"]),observed_peak_kW=run["peak_kW"],
                            overload_kW=max(F(),run["peak_kW"]-cap),
                            proven_ceiling_kW=run["peak_ceiling_kW"],
                            simulated_loss_kWh=run["loss_kWh"],
                            full_dispatch_kW=full["peak_kW"],full_loss_kWh=full["loss_kWh"]))
    return dict(upper_padding=margin,initial_kWh=initial,least_guarded_cap_kW=cap,days=results)


def study(days):
    s=prepare(days)
    a=design(s,F(190))
    return dict(training=[d.isoformat() for d in DAYS[:15]],
                weekday_median_cap_kW=minimum(s.fixed())[0],
                design_for_190_kW={k:v for k,v in a.items() if k!="example_dispatch"},
                trials=[trial(days,F(p,100),i) for i,p in [(100,0),(200,0),(100,5),(100,10)]])


def file_contents(days):
    model=prepare(days)
    inp=dict(capacity=200,charge=100,discharge=100,initial=100,eta_charge=0.9,eta_discharge=0.9,
             hours=[0.5]*48,low=[0]*48,demand=list(map(float,model.demand)),high=list(map(float,model.hi)))
    return {"sanctuary-weekdays.csv":dump_csv(days),
            "sanctuary.json":json.dumps(inp,indent=2)+"\n",
            "sanctuary-results.json":json.dumps(study(days),indent=2,default=str)+"\n"}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source",type=Path)
    parser.add_argument("--create",action="store_true",help="Create files once, without overwriting.")
    args=parser.parse_args()
    readings=source_data(args.source) if args.source else read_csv(HERE/"sanctuary-weekdays.csv")
    for name,content in file_contents(readings).items():
        output=HERE/name
        if args.create:
            with output.open("x",encoding="utf8",newline="\n") as f:
                f.write(content)
        if output.read_text(encoding="utf8")!=content:
            raise ValueError("Reproduction failed for "+name)
    if prepare(readings)!=Plant.load(HERE/"sanctuary.json"):
        raise ValueError("JSON representation lost precision.")
    for t in study(readings)["trials"]:
        print("Start",t["initial_kWh"],"kWh, upper padding",t["upper_padding"],
              "minimum",t["least_guarded_cap_kW"],"kW")
        for rec in t["days"]:
            print(rec["date"], *(f"{float(rec[k]):.3f}" for k in
                  ("original_kW","observed_peak_kW","overload_kW","miss_kW","simulated_loss_kWh")))
