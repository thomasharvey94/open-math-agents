"""Emit per-row checks so individual kernel reductions stay small."""
from SixMultiGen import write, family, ns
def block(name,proof,qs,goal):
    lines=[]
    for q in qs:
        prefix=f'{name}_{q}'
        for s in range(len(family[q+(1 if name=='move' else 0)])):
            lines+=[f'private theorem {prefix}_{s} : {goal(q,s)} := by {proof}']
        ty=f'Fin (size {q+(1 if name=="move" else 0)})'
        lines+=['',f'theorem {prefix} (s : {ty}) : {goal(q,"s.val")} := by',
                '  fin_cases s']
        for s in range(len(family[q+(1 if name=='move' else 0)])):
            lines+=[f'  · exact {prefix}_{s}']
        lines+=['']
    return lines

opts=['set_option maxHeartbeats 0','set_option maxRecDepth 16000','']
words=['import SixMultiFamily','','namespace '+ns,'open SixSimple','open PetersenCounts (full)','',
    'def CheckWord (q s : ℕ) : Prop :=',
    '  let R := base q s',
    '  (closed R (finalRow R) = true ∧ read (finalRow R) root = full edges.length) ∧',
    '    baseWord q s = word R','',
    'instance (q s : ℕ) : Decidable (CheckWord q s) := by unfold CheckWord; infer_instance','',
    'theorem represents_of_check {q s : ℕ} (h : CheckWord q s) : Represents (base q s) (baseWord q s) := by',
    '  rw [h.2]','  exact word_iff _ h.1','']+opts
words+=block('initial','decide +kernel',range(9,4,-1),lambda q,s:f'CheckWord {q} {s}')
words+=['end '+ns,'#print axioms '+ns+'.initial_5']
write('SixMultiInitial',words)

steps=['import SixMultiCover','','namespace '+ns,'']+opts
steps+=block('move','decide +kernel',range(10,4,-1),
             lambda q,s:f'∀ e : Fin {q+1}, Correct {q} {s} e.val')
for q in range(10,4,-1):
    parent='top' if q==10 else f'complete_{q+1}'
    steps.append(f'theorem complete_{q} : Complete {q} := descend (by decide) {parent} move_{q}')
steps+=['','end '+ns,'#print axioms '+ns+'.complete_5']
write('SixMultiTransitions',steps)

from math import comb
# Each block is a separate Lean module to bound peak memory during kernel replay.
imports=[]
tests=['','namespace '+ns,'']+opts
for q in range(9,4,-1):
    count=len(family[q])
    chunk=1000//comb(10,11-q)
    for start in range(0,count,chunk):
        name=f'SixMultiBlock{q}_{start}'
        imports+=['import '+name]
        lines=['import SixMultiTests','','namespace '+ns,'']+opts
        for s in range(start,min(count,start+chunk)):
            lines+=[f'theorem bound_{q}_{s} : allExtras {q} {11-q} 0 (baseWord {q} {s}) = true := by decide +kernel']
        lines+=['','end '+ns]
        write(name,lines)
    tests += [f'theorem bound_{q} : Enumerated {q} := by', '  intro s','  fin_cases s']
    for s in range(count):
        tests+=[f'  · exact bound_{q}_{s}']
    tests+=['']
tests+=['end '+ns,'#print axioms '+ns+'.bound_7']
write('SixMultiEnumerated',imports+tests)

