"""Derive an hourly witness from every quarter-hour dispatch in the benchmark."""
from fractions import Fraction as Q
from statistics import median
import csv
from replay import HERE, days, gentle, site


def compare(day,values,row):
    fine=site(values)
    cap=Q(row["cap_kW"])
    run=gentle(fine,cap,values)
    p=run["battery_kW"]
    x=run["stored_kWh"]
    averaged=tuple(sum(values[j:j+4])/4 for j in range(0,96,4))
    hour=site(averaged,length=Q(1))
    grid=[]
    for i,demand in enumerate(averaged):
        j=i*4
        energy=x[j]-x[j+4]
        command=hour.power(i,energy)
        if not (-fine.C<=command<=fine.D and command>=sum(p[j:j+4])/4 and
                0<=demand-command<=cap and hour.draw(i,command)==energy):
            raise ArithmeticError((day,i))
        grid.append(demand-command)
    hourly=Q(row["hourly_cap_kW"])
    if not hourly<=max(grid)<=cap:
        raise ArithmeticError(day)
    return (cap-hourly,day,cap,hourly,max(grid))


if __name__=="__main__":
    with (HERE/"daily.csv").open() as f:
        rows={r["date"]:r for r in csv.DictReader(f)}
    result=[compare(day,values,rows[day]) for day,values in days()]
    print(len(result)*24,"hourly witnesses")
    for title,r in [("largest",max(result)),("smallest",min(result))]:
        gap,day,fine,hour,witness=r
        print(title,day,*(round(float(x),6) for x in [gap,fine,hour,witness]))
    print("Median kW gap",float(median(r[0] for r in result)))
    print("Days with a gap >= 10 kW",sum(r[0]>=10 for r in result))
