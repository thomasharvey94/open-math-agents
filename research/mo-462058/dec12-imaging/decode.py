"""Recover all masks for a sequence of exact complete corner histograms."""
from argparse import ArgumentParser
import json
from pathlib import Path
from random import Random
from orientations import solve, canonical
from readout import histogram, parse_image


def readouts(image,stop):
    return [{str(x):cnt for x,cnt in sorted(histogram(image,n).items())}
            for n in range(stop+1)]


def decode(data,radius):
    if not isinstance(data,list) or not 1<=len(data)<=10:
        raise ValueError("Supply one histogram per even length starting at zero, up to 18 steps.")
    totals=[]
    squares=[]
    for n,row in enumerate(data):
        if not isinstance(row,dict) or not all(isinstance(k,str) and k.isascii() and k.isdigit()
                and str(int(k))==k and int(k)<=2*n+1 and type(x) is int and x>0 for k,x in row.items()):
            raise ValueError("Each histogram must contain canonical visit counts and positive counts.")
        if sum(row.values())!=histogram(set(),n).total():
            raise ValueError(f"Incorrect number of returns for length {2*n}.")
        totals.append(sum(int(k)*x for k,x in row.items()))
        squares.append(sum(int(k)**2*x for k,x in row.items()))
    stop=len(data)-1
    if not 0<=radius<=stop:
        raise ValueError("Radius must be between zero and the last half-length.")
    # At most 25 strict-upper sites for n<=9. Fail explicitly if this
    # example search's work limit is exceeded, without any uniqueness claim.
    initial=solve(dict(totals=totals,squares=squares),stop,1000000)
    masks=set()
    passed=0
    for points in initial["images"]:
        if readouts(set(points),stop)==data:
            masks.add(canonical({p for p in points if sum(p)<=radius}))
            passed+=1
    if not masks:
        raise ValueError("No binary image fits these exact histograms.")
    return dict(radius=radius,through=2*stop,moment_candidates=len(initial["images"]),
                histogram_candidates=passed,unique_up_to_reflection=len(masks)==1,images=sorted(masks))


def check():
    report=json.loads(Path(__file__).with_name("radius-five.json").read_text())
    a,b=[set(map(tuple,report["penultimate"][k])) for k in ("a","b")]
    data=readouts(a,8)
    assert data[:-1]==readouts(b,7)
    earlier=decode(data[:-1],5)
    assert not earlier["unique_up_to_reflection"]
    assert decode(data,5)["images"]==[canonical({p for p in a if sum(p)<=5})]
    assert decode(readouts(b,8),5)["images"]==[canonical({p for p in b if sum(p)<=5})]
    rng=Random(462058)
    for _ in range(48):
        mask={(i,n-i) for n in range(9) for i in range(n+1) if rng.randrange(2)}
        exact=decode(readouts(mask,8),5)
        assert exact["images"]==[canonical({p for p in mask if sum(p)<=5})]
    malformed=readouts(b,8)
    malformed[0]={"0":2}
    try:
        decode(malformed,5)
    except ValueError:
        pass
    else:
        raise AssertionError("Invalid histogram accepted")
    print("Radius-five lower-bound pair, 48 unrestricted extensions and invalid input passed.")


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    source=p.add_mutually_exclusive_group(required=True)
    source.add_argument("--check",action="store_true")
    source.add_argument("--image",type=parse_image)
    source.add_argument("--input",type=Path)
    p.add_argument("--through",type=int,default=16)
    p.add_argument("--radius",type=int,default=5)
    args=p.parse_args()
    try:
        if args.check:
            check()
        elif args.image is not None:
            if not 0<=args.through<=18 or args.through%2:
                p.error("Choose an even length from zero to 18")
            print(json.dumps(readouts(args.image,args.through//2)))
        else:
            data=json.loads(args.input.read_text(encoding="utf-8-sig"))
            print(json.dumps(decode(data,args.radius),indent=2))
    except (ValueError,OSError,RuntimeError) as error:
        p.error(str(error))
