#!/usr/bin/env bash
# Compile one or more local Lean modules with a fresh, shared dependency build.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ -d "$here/../lean/lean-4.33.1-linux/bin" ]]; then
    export PATH="$here/../lean/lean-4.33.1-linux/bin:$PATH"
fi
if [[ -z "${MATHLIB_PROJECT:-}" ]]; then
    MATHLIB_PROJECT="$here"
    shared="/var/tmp/lefttosolve-formal-9097e2f-$(id -u)/project"
    if [[ ! -d "$here/.lake/packages/mathlib" && -d "$shared/.lake/packages/mathlib" ]]; then
        MATHLIB_PROJECT="$shared"
    fi
fi
cd "$MATHLIB_PROJECT"
export PATH="$(lake env printenv PATH)"
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
python3 - "$here" "$@" <<'PY'
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import os
import re
import shutil
import subprocess
import sys
root = Path(sys.argv[1])
local = {path.stem:path for path in root.glob('*.lean')}
for source in (root.parent / 'dec12-energy').glob('*.lean'):
    local.setdefault(source.stem, source)
requested = sys.argv[2:] or ['Gentle']
built = set()
fingerprints = {}
cache = os.environ.get('NETWORK_LEAN_CACHE')
if cache:
    cache = Path(cache)
    cache.mkdir(exist_ok=True,parents=True)
    config = subprocess.check_output(['lean','--version'])
    for name in ('lean-toolchain','lake-manifest.json'):
        if Path(name).is_file():
            config += Path(name).read_bytes()
with TemporaryDirectory() as stage:
    env = dict(os.environ, LEAN_PATH=stage+os.pathsep+os.environ['LEAN_PATH'])
    def build(module):
        if module in built:
            return
        source = local[module]
        source_bytes = source.read_bytes()
        deps = []
        for line in source_bytes.decode('utf-8-sig').splitlines():
            match = re.fullmatch(r'import\s+([\w. ]+)',line.strip())
            if match:
                for dep in match[1].split():
                    if dep in local:
                        build(dep)
                        deps.append(dep)
        if cache:
            key = sha256(config+b'\0'+module.encode()+b'\0'+source_bytes+
                         b''.join(fingerprints[d] for d in deps)).digest()
            fingerprints[module] = key
            entry = cache/key.hex()
            if (entry/'complete').is_file():
                for artifact in entry.glob(module+'.olean*'):
                    shutil.copyfile(artifact,Path(stage)/artifact.name)
                built.add(module)
                return
        (Path(stage)/source.name).write_bytes(source_bytes)
        print('Checking',module,flush=True)
        subprocess.run(['lean','-j','1','-DautoImplicit=false','-o',module+'.olean',source.name],
                       cwd=stage,env=env,check=True)
        if cache:
            entry.mkdir(exist_ok=True)
            for artifact in Path(stage).glob(module+'.olean*'):
                unique = entry/(artifact.name+'.'+str(os.getpid()))
                shutil.copyfile(artifact,unique)
                unique.replace(entry/artifact.name)
            (entry/'complete').touch()
        built.add(module)
    for module in requested:
        build(module)
PY
