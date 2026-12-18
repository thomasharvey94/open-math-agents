#!/usr/bin/env python3
"""Brute-force cross-check of check_pi37.pauli_type_matrix and of the permutation
reduction: for small n, compare <S_w, P S_w'> computed from explicit 2^n vectors, with
P placed on random (not first) qubits, against the closed form. Stdlib only."""
import itertools, random, sys
sys.path.insert(0, '.')
from check_pi37 import pauli_type_matrix
def apply(P, n, vec):   # P: dict qubit->'X'/'Y'/'Z'; vec: dict bitstring tuple -> complex
    out = {}
    for bits, a in vec.items():
        b = list(bits); ph = 1
        for q, op in P.items():
            if op == 'X': b[q] ^= 1
            elif op == 'Y': ph *= 1j * (-1) ** b[q]; b[q] ^= 1
            else: ph *= (-1) ** b[q]
        t = tuple(b); out[t] = out.get(t, 0) + ph * a
    return out
random.seed(1); bad = 0; cnt = 0
for n in (6, 7, 9):
    S = {w: {b: 1 for b in itertools.product((0, 1), repeat=n) if sum(b) == w} for w in range(n + 1)}
    for x in range(4):
        for y in range(4):
            for z in range(4):
                if x + y + z > min(6, n): continue
                qs = random.sample(range(n), x + y + z)
                P = {q: 'X' for q in qs[:x]}; P.update({q: 'Y' for q in qs[x:x + y]}); P.update({q: 'Z' for q in qs[x + y:]})
                for w in range(n + 1):
                    for wp in range(n + 1):
                        v = apply(P, n, S[wp]); val = sum(v.get(b, 0) for b in S[w])
                        re, im = pauli_type_matrix(n, x, y, z, w, wp); cnt += 1
                        if abs(val - complex(re, im)) > 1e-9: bad += 1
print('compared', cnt, 'matrix elements; mismatches:', bad); assert bad == 0
