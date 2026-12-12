"""Run the independent numerical checks below the rational envelope bound."""
from pathlib import Path
from subprocess import check_output
from wide_tail import cutoff, envelope
import argparse
import json

def run(k):
    m=cutoff(k)
    val=envelope(k,m)
    if not val<1:
        raise ArithmeticError("Invalid cutoff")
    report=json.loads(check_output([str(exe),str(k),str(k),str(m),str(args.threads)]))
    if (report["k"],report["first_m"],report["stop_m_exclusive"],report["cases"])!=(
            k,k,m,(m-k)*(m-k+1)//2):
        raise ArithmeticError("Coverage mismatch")
    report["envelope"]=str(val)
    path=here/f"routh-{k}.json"
    if args.verify:
        if json.loads(path.read_text())!=report:
            raise ArithmeticError("Certificate changed")
    else:
        path.write_text(json.dumps(report,indent=2,sort_keys=True)+"\n",encoding="ascii")
    print(k,m,report["cases"],report["max_bits"],flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("start",type=int)
    p.add_argument("end",type=int)
    p.add_argument("--threads",type=int,default=4)
    p.add_argument("--verify",action="store_true")
    args=p.parse_args()
    if not 2<=args.start<=args.end<=64:
        p.error("Expected 2 <= start <= end <= 64")
    here=Path(__file__).resolve().parent
    exe=here/"build"/"disk_exact"
    for k in range(args.start,args.end+1):
        run(k)
