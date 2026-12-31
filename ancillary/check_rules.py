"""Compares the finite rules in the folder rules with exhaustive enumeration.      python3 check_rules.py [n]   (default n=9)
The rules of {1234,1243}, {1234,1324}, {1234,2143}, {1243,1324}, {1243,2134} count by length only.  Requires python-flint."""
import os, sys
from collections import defaultdict
from check_formulas import table, N0 as N
from exact import load
LENGTH = ('1234 1243', '1234 1324', '1234 2143', '1243 1324', '1243 2134')
def count(T):
    """numbers of involutions by length and descents; a label is a type with the sizes of its groups"""
    lev = [defaultdict(int) for _ in range(N + 3)]; lev[0][0, (), 0] = 1; out = []
    for n in range(N + 1):
        o = defaultdict(int)
        for (i, size, k), c in lev[n].items():
            o[k] += c; r = len(size)
            for z in T[i]['tr']:
                top = size[z['g']] if z['g'] >= 0 else 1
                for p in range(1, top + 1):
                    if z['wh'][0] == 'p' and ((p > 1) != (z['wh'][1] == '>') or (p < top) != (z['wh'][-2] == '<')): continue
                    new = tuple(sum(a * b for a, b in zip(f, size)) + f[r] * p + f[r + 1] for f in z['f']); assert all(v > 0 for v in new)
                    if n + z['x'] <= N: lev[n + z['x']][z['to'], new, k + z['d']] += c
        out.append(o)
    return out
if __name__ == '__main__':
    good = tot = 0
    for f in sorted(os.listdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'rules'))):
        name = f[:-4].replace('_', ' '); R = count(load(name)); T = table(name.split()); tot += 1
        ok = all(sum(a.values()) == sum(b.values()) for a, b in zip(R, T)) if name in LENGTH else [dict(a) for a in R] == [dict(b) for b in T]
        good += ok; print('{%s}' % name.replace(' ', ','), 'length' if name in LENGTH else 'length and descents', 'ok' if ok else 'FAILED', flush=True)
    print(good, 'of', tot, 'rules agree with the enumeration up to length', N); sys.exit(good != tot)
