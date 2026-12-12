"""Replay independent Python tests, the first-moment search and small full searches."""
from pathlib import Path
import argparse
import json
from subprocess import run
from sys import executable
from direct_search import search
from full_search import complete
from shell_search import scan

here=Path(__file__).resolve().parent


def compare(name,data):
    if json.loads((here/name).read_text())!=json.loads(json.dumps(data)):
        raise ArithmeticError("Replay differed from "+name)
    print(name,"matches",flush=True)


def finite():
    reports=[]
    for r in range(1,5):
        report=search(r,6)
        if report["history"][-1]["survivors"]!=0:
            raise ArithmeticError("Unresolved final layer")
        if r>=2:
            independent=complete(r,report["through"]//2)
            if max(independent["complete_examples"],default=r-1)+1!=report["through"]//2:
                raise ArithmeticError("The two searches disagree")
            if independent["complete_examples"] and set(independent["complete_examples"])!=set(
                    range(r,report["through"]//2)):
                raise ArithmeticError("Inconsistent prefix")
            report["second_method"]=independent
        reports.append(report)
    return reports


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--browser",action="store_true",help="Include Chrome and Playwright tests.")
    parser.add_argument("--five",action="store_true",help="Also repeat the slower radius-five enumeration.")
    args=parser.parse_args()
    if not __debug__:
        parser.error("Run without Python optimization flags so all assertions are checked.")
    for path in ["assemble","readout","recover","orientations","decode","shell_search","orientation_search",
                 "direct_search"]:
        run([executable,str(here/(path+".py")),"--check"],check=True)
    if args.browser:
        run([executable,str(here/"check_lab.py")],check=True)
    compare("shell-219.json",scan(219))
    compare("finite.json",finite())
    from readout import histogram
    witness=json.loads((here/"radius-five.json").read_text())["penultimate"]
    a,b=(set(map(tuple,witness[label])) for label in ("a","b"))
    inside=lambda p:{v for v in p if sum(v)<=5}
    assert inside(a)!=inside(b) and inside(a)!={(y,x) for x,y in inside(b)}
    assert all(histogram(a,n)==histogram(b,n) for n in range(8))
    assert histogram(a,8)!=histogram(b,8)
    print("Radius-five lower-bound example verified.",flush=True)
    if args.five:
        from radius_five import verify
        compare("radius-five-cross.json",verify())
        result=search(5,8)
        compare("radius-five.json",dict(radius=5,through=result["through"],
            survivors=[item["survivors"] for item in result["history"]],
            penultimate=result["history"][-2]))
