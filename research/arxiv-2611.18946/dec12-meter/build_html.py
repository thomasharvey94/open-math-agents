"""Build the standalone quarter-hour replay without fetching external resources."""
import csv
import json
from pathlib import Path
import sys

root=Path(__file__).resolve().parent
with (root/"warehouse.csv").open() as f:
    source=list(csv.reader(f))[1:]
data=[[source[i][0],int(source[i-1][-1]),*map(int,source[i][1:])] for i in range(28,len(source))]
if len(data)!=256 or any(len(r)!=98 for r in data):
    raise ValueError("Expected 256 days")
payload=json.dumps(data,separators=(",",":")).replace("<",r"\u003c")
page=(root/"template.html").read_text(encoding="utf8").replace("__ROWS__",payload)
dest=root/"warehouse.html"
if "--verify" in sys.argv:
    if dest.read_text(encoding="utf8")!=page:
        raise ValueError("Warehouse data differ from the page")
else:
    dest.write_bytes(page.encode("utf8"))
