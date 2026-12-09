"""Sufficient robust margins for the winning full-tree topology, in original model units."""
from fractions import Fraction
from math import isqrt
from pathlib import Path
import json
from check import certify


def sqrt_upper(x,den=10**14):
    floor=isqrt((x.numerator*den**2)//x.denominator)
    return Fraction(floor+int(floor**2*x.denominator<x.numerator*den**2),den)


def stability(data):
    bounds=certify(data)
    best=min(range(len(bounds)),key=lambda i:bounds[i][1])
    upper=bounds[best][1]
    W=sum(t["population"] for t in data["terminals"])
    singletons=[Fraction(t["population"]*(W-t["population"]),W**2) for t in data["terminals"]]
    primal_rate=sum(map(sqrt_upper,singletons))
    radii=[]
    ratios=[]
    for i,(lower,_,_) in enumerate(bounds):
        if i==best: continue
        q=data["candidates"][i]["loads"]
        dual_rate=sum(sqrt_upper(Fraction(sum(v*v for v in z),q["denominator"]**2)) for z in q["numerators"])
        radii.append((lower-upper)/(primal_rate+dual_rate))
        ratios.append((lower-upper)/(lower+upper))
    return min(radii),min(ratios)


if __name__=="__main__":
    d=json.loads(Path(__file__).with_name("oregon-certificate.json").read_text())
    displacement,relative_weight=stability(d)
    if min(displacement,relative_weight)<=0:
        raise ValueError("nominal full-tree winner not separated")
    print("Common displacement radius (metres), rounded down:",float((displacement*100).__floor__()/100))
    print("Independent population perturbation (percent), rounded down:",
          float((relative_weight*100*10000).__floor__()/10000))
