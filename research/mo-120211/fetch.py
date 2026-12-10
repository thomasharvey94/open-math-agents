"""Stage only the six immutable upstream Lean sources after checking their SHA-256."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen
import re
import sys

COMMIT = "fdafb07828e9002f5db19c3c8ac9486b0e45d3c6"
BASE = f"https://raw.githubusercontent.com/lefttosolve2/open-math-agents/{COMMIT}/"
FILES = [
    ("statements/mo-120211.lean", "OMAStatements/S_mo_120211.lean",
     "3b1fd9f981cc57c9c9fb9db3ab20255f5a214f8c4f6348d1f2432daa34d4af38"),
    ("reductions/mo-120211.R1.lean", "OMAReductions/R_mo_120211_R1.lean",
     "006fdd82d5ffbad268c8ef64665deb35a96ca2fdec769a735c7845338ca16d68"),
]
for i,digest in enumerate((
    "c69b3f5fa8f77ddcf74260720a8a2f348a88b1feeaf14dd22afb53e323fd378c",
    "f23da65ae229bc76ffe74c3f2d37b4f8daca1a5b73eb38bd8cf60b1492c5fd12",
    "8cda6f1779a3797a0f849958f93ce0d7cc507972a699a62da861017059318ac7",
    "8773acb47111f57d677f39fe47233058031c51da67705c38a097f4e0f2355fa5"),1):
    FILES.append((f"proofs/mo-120211.R1.H{i}.lean",f"Child{i}.lean",digest))


def stage(entry,out):
    path,target,digest = entry
    cache = out/"upstream"/path
    if cache.is_file():
        raw = cache.read_bytes()
    else:
        with urlopen(BASE+path,timeout=90) as response:
            raw = response.read()
    if sha256(raw).hexdigest()!=digest:
        raise ValueError(f"upstream hash mismatch: {path}")
    cache.parent.mkdir(parents=True,exist_ok=True)
    cache.write_bytes(raw)
    src = raw.decode("utf-8")
    if path.startswith("proofs/"):
        i = target[5]
        if src.count("theorem OMA.solution :")!=1:
            raise ValueError(f"unexpected proof export: {path}")
        src = re.sub(r"\bMO120211\b",f"MO120211Child{i}",src)
        src = src.replace("theorem OMA.solution :",f"theorem AttributedRoots.child{i} :")
    dest = out/target
    dest.parent.mkdir(parents=True,exist_ok=True)
    dest.write_bytes(src.encode("utf-8"))
    print(digest,path,flush=True)


if __name__=="__main__":
    destination = Path(sys.argv[1])
    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(lambda entry:stage(entry,destination),FILES))
