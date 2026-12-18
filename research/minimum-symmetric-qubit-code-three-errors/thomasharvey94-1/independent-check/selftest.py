"""Self-tests for verify37.py: brute-force matrix elements at small n, and mutation tests."""
import json, random, sys, copy, io, contextlib
from itertools import product
from fractions import Fraction as F
import verify37 as V

def brute(n, x, y, z, v, w):
    k = x + y + z
    ops = ['X'] * x + ['Y'] * y + ['Z'] * z + ['I'] * (n - k)
    tot = 0j
    for s in product((0, 1), repeat=n):
        if sum(s) != w: continue
        t, ph = list(s), 1
        for i, o in enumerate(ops):
            b = s[i]
            if o == 'X': t[i] = 1 - b
            elif o == 'Y': t[i] = 1 - b; ph *= 1j * (-1) ** b
            elif o == 'Z': ph *= (-1) ** b
        if sum(t) == v: tot += ph
    return round(tot.real), round(tot.imag)

bad = 0; cnt = 0
for n in (5, 6, 7):
    for x in range(4):
        for y in range(4):
            for z in range(4):
                if x + y + z > min(n, 6): continue
                for v in range(n + 1):
                    for w in range(n + 1):
                        cnt += 1
                        if brute(n, x, y, z, v, w) != V.pauli_matrix_element(n, x, y, z, v, w): bad += 1
print(f"matrix elements: {cnt} compared, {bad} mismatches")

d = json.load(open('code37.json'))
def run(dd):
    json.dump(dd, open('tmp.json', 'w'))
    with contextlib.redirect_stdout(io.StringIO()):
        try: return V.main('tmp.json')
        except AssertionError: return False
m1 = copy.deepcopy(d); m1['re_u'][3] = str(F(m1['re_u'][3]) + F(1, 10**25))
m2 = copy.deepcopy(d); m2['scales'][5] = '1/126117'
m3 = copy.deepcopy(d); m3['im_u'] = [str(-F(t)) for t in d['im_u']]   # complex conjugate: should pass
m4 = copy.deepcopy(d); m4['re_u'][7] = str(F(m4['re_u'][7]) + F(1, 10**40))  # inside radius: should pass
print("shift 1e-25 (should FAIL):", run(m1))
print("bad scale (should FAIL):", run(m2))
print("conjugate (should PASS):", run(m3))
print("shift 1e-40 (should PASS):", run(m4))
