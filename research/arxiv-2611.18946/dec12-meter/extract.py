"""Extract eligible UTC days from the OPSD 2020-04-15 cumulative warehouse meter."""
import csv
from datetime import datetime, timedelta
from decimal import Decimal
from hashlib import sha256
from pathlib import Path
import sys

COLUMN="DE_KN_industrial1_grid_import"
SOURCE="https://data.open-power-system-data.org/household_data/2020-04-15/household_data_15min_singleindex.csv"
DIGEST="eca7dee5ac6e53373cd0209bc05ba3383cd860bfa5d5e995f74fa78db8857c58"
HERE=Path(__file__).resolve().parent
OUT=HERE/"warehouse.csv"


def extract(path):
    if sha256(path.read_bytes()).hexdigest()!=DIGEST:
        raise ValueError("Unexpected source version")
    data={}
    with path.open(newline="",encoding="utf-8-sig") as stream:
        for row in csv.DictReader(stream):
            key=row["utc_timestamp"]
            if not (key.startswith("2017-") or key=="2016-12-31T23:45:00Z") or not row[COLUMN]:
                continue
            when=datetime.fromisoformat(key.rstrip("Z"))
            if when in data:
                raise ValueError("Duplicate timestamp")
            if COLUMN.lower() in row["interpolated"].lower():
                continue
            wh=Decimal(row[COLUMN])*1000
            if int(wh)!=wh:
                raise ValueError("Expected integral Wh")
            data[when]=int(wh)
    days=[]
    for d in range(365):
        start=datetime(2017,1,1)+timedelta(days=d)
        # OPSD resamples cumulative values with .last() in left-labeled bins.
        # Attribute each difference to the timestamp of the later bin.
        series=[data.get(start+timedelta(minutes=15*i)) for i in range(-1,96)]
        if None in series:
            continue
        increments=[b-a for a,b in zip(series,series[1:])]
        if min(increments)<0:
            continue
        if sum(increments)!=series[-1]-series[0]:
            raise ArithmeticError("Energy balance failed")
        days.append([start.date().isoformat(),*increments])
    return days


if __name__=="__main__":
    data=extract(Path(sys.argv[1]) if len(sys.argv)>1 else HERE/"source.csv")
    print(len(data),"complete UTC days",data[0][0],"through",data[-1][0])
    fields=["date"]+[f"Wh_{i//4:02}{15*(i%4):02}" for i in range(96)]
    with OUT.open("w",encoding="ascii",newline="") as f:
        csv.writer(f,lineterminator="\n").writerows([fields,*data])
