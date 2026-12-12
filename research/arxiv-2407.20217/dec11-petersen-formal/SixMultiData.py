"""Generate nine truth tables and certify them against physical reachability."""
from pathlib import Path
import re
here=Path(__file__).resolve().parent
source=(here/'SixSimpleData.lean').read_text(encoding='utf-8').split('def rep :')[1].split('def profile')[0]
reps=[[(int(a),int(b)) for a,b in re.findall(r'\((\d),(\d)\)',row)] for row in source.splitlines() if '![(' in row]
assert len(reps)==9 and all(len(g)==11 for g in reps)
def connected(g,s):
    hit={0}
    for _ in range(5):
        for i,(a,b) in enumerate(g):
            if (s>>(10-i))&1 and (a in hit or b in hit):
                hit.update((a,b))
    return int(len(hit)==6)
def truth(g):
    return sum(connected(g,s)<<s for s in range(2048))

header = """import SixMultiWord

namespace OMA.S_arxiv_2407_20217.SixMulti
open SixSimple
open PetersenCounts (full)

/-- Precomputed truth words. Each bit represents a set of live physical links. -/
def table : Shape → ℕ := ![
"""
tail = """]

set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem check (s : Shape) :
    (closed (rep s) (finalRow (rep s)) = true ∧ read (finalRow (rep s)) root = full edges.length) ∧
    table s = word (rep s) := by
  fin_cases s <;> decide +kernel

theorem represents_table (s : Shape) : Represents (rep s) (table s) := by
  rw [(check s).2]
  exact word_iff (rep s) (check s).1

end OMA.S_arxiv_2407_20217.SixMulti
#print axioms OMA.S_arxiv_2407_20217.SixMulti.represents_table
"""
(here/'SixMultiData.lean').write_text(header+',\n'.join('  '+hex(truth(g)) for g in reps)+tail,encoding='utf-8',newline='\n')

