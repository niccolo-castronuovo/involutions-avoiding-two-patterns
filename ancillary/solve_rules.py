"""Step 3 of the procedure (Section 3.4 of the paper) for the 54 classes of Theorem 5.1 and the 2 classes of Remark 5.7:
solves the equations of the rules exactly and compares the solutions with the formulas of the paper; equality means equality of functions.
Usage: python3 solve_rules.py [PATTERN [PATTERN]]
The class {1432,2143} is treated by the program solve_1432_2143.py, which is called at the end.
The rules are read from the folder rules.  Requires python-flint."""
import os, sys, time
import exact
from exact import E, FE, N, Sys, lam, load, mono, setup, solve_sparse, sq
import formulas_exact as fe
# class to which the rule belongs, names of the series lambda different from 1 (function lam in exact.py), name of the formula
CL = [('1234 1342', ['V', 'A', 'F1234'], '1234 1342'),
      ('1234 2341', ['A'], '1234 2341'),
      ('1243 2341', ['A'], '1243 2341'),
      ('1324 1342', ['W', 'D', 'F1324'], '1324 1342'),
      ('1324 2341', ['A'], '1324 2341'),
      ('1342 2314', ['A'], '1342 2314'),
      ('3124 4123', ['A'], '1342 2341'),
      ('1423 2134', ['U'], '1342 2134'),
      ('1432 2431', ['B', 'D', 'K'], '1432 2431'),
      ('1432 3214', ['B', 'E'], '1432 3214'),
      ('1432 3241', ['B'], '2431 3214'),
      ('3214 4312', ['B'], '1432 3421'),
      ('1432 4231', ['B', 'C', 'H'], '1432 4231'),
      ('2431 3241', ['B'], '2431 3241'),
      ('4213 4312', ['B'], '2431 3421'),
      ('4213 4231', ['B', 'C'], '2431 4231'),
      ('3421 4231', ['B'], '3421 4231'),
      ('1234 1243', ['S'], 'length'),
      ('1243 1324', ['S'], 'length'),
      ('1243 2134', ['B'], 'length'),
      ('1234 1432', [], '1234 1432'),
      ('1234 2143', [], 'length'),
      ('1234 2413', [], '1234 2413'),
      ('1234 2431', [], '1234 2431'),
      ('1234 3421', [], '1234 3421'),
      ('2134 2413', ['Z', 'G'], '1243 2413'),
      ('1243 2431', ['D', 'T'], '1243 2431'),
      ('2134 1432', [], '1243 3214'),
      ('2134 4132', [], '1243 3241'),
      ('2134 4312', [], '1243 3421'),
      ('2134 4231', ['R'], '1243 4231'),
      ('1324 2413', ['D', 'G'], '1324 2413'),
      ('1324 2431', ['D', 'Q'], '1324 2431'),
      ('1324 3421', [], '1324 3421'),
      ('3124 2413', ['X'], '1342 2413'),
      ('1342 2431', ['D'], '1342 2431'),
      ('3124 1432', [], '1342 3214'),
      ('3124 4132', [], '1342 3241'),
      ('3124 4312', [], '1342 3421'),
      ('1342 4231', [], '1342 4231'),
      ('1432 2341', [], '1432 2341'),
      ('3214 2413', ['Y'], '1432 2413'),
      ('2143 2341', [], '2143 2341'),
      ('2143 2431', ['D'], '2143 2431'),
      ('2143 3421', [], '2143 3421'),
      ('2143 4231', ['R'], '2143 4231'),
      ('2341 2413', [], '2341 2413'),
      ('2341 2431', [], '2341 2431'),
      ('2341 3421', [], '2341 3421'),
      ('2341 4231', [], '2341 4231'),
      ('2413 2431', ['D'], '2413 2431'),
      ('2413 3421', [], '2413 3421'),
      ('2413 4231', ['G'], '2413 4231')]
# the same for the two classes with one pattern; here only the exponent k=0 is needed
ONE = [('2341', ['A'], '2341'), ('2431', ['B', 'D', 'P'], '2431')]
def solve(name, names, y1=False):
    """the exponent k of lambda=1 is at most 1; if this is not enough and no other lambda is used, it is at most 2"""
    for k in (1, 2) if not names else (0,) if ' ' not in name else (1,):
        x, y, t, w = setup(y1); L = [N(1)] + [lam(n, x, y) for n in names]; T = load(name)
        S = Sys(FE, x, y, L, [k] + [0] * len(names), T); eq = S.build(); ok, F = solve_sparse(FE, eq, S.var[(0, ())])
        if ok: break
    return ok, F, len(T), len(S.var), k
def printed(key):
    """the functions of {1243,3214} and {1243,4231} are read from the file systems/rational_functions.txt"""
    L = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'systems', 'rational_functions.txt')).read().split('\n'); i = L.index('{%s}' % key.replace(' ', ','))
    a, b = [eval(L[k].split('=', 1)[1].replace('^', '**'), dict(x=exact.X, y=exact.Y)) for k in (i + 2, i + 3)]; return E(exact.Q(a, b))
def formula(name, y1):
    x = mono(1, 0); o = N(1)
    if name == '1234 2143': return (o - x) * (o - N(2) * x).inv()
    if name == '1243 2134':
        r = sq(o - N(4) * x * x); return (N(2) - N(3) * x - N(8) * x * x + N(13) * x * x * x - N(2) * x * x * x * x + x * (o - N(3) * x * x) * r) * (N(2) * (o - N(2) * x) * (o - N(4) * x * x - x * x * x * x)).inv()
    r = sq((o + N(2) * x - x * x) * (o - N(2) * x - x * x).inv()); return ((o - x) + (o + x) * r) * N(2).inv()
if __name__ == '__main__':
    good = tot = 0
    for name, names, key in CL + ONE:
        if len(sys.argv) > 1 and name != ' '.join(sys.argv[1:]): continue
        y1 = key == 'length'; t0 = time.time(); ok, F, nf, nv, k = solve(name, names, y1); tot += 1
        eqv = ok and ((F - formula(name, y1)).zero() if key == 'length' else (F - printed(key)).zero() if key in ('1243 3214', '1243 4231') else fe.equal(F, key)); good += eqv
        print('{%s}: %d types, %d series lambda, k <= %d, %d unknown coefficients, %s, %.0fs' % (name.replace(' ', ','), nf, 1 + len(names), k, nv, 'solution equal to the formula' if eqv else 'FAILED', time.time() - t0), flush=True)
    if len(sys.argv) == 1 or sys.argv[1:] == ['1432', '2143']:
        import solve_1432_2143; tot += 1; good += solve_1432_2143.main()
    if not tot: sys.exit('unknown pair of patterns: ' + ' '.join(sys.argv[1:]))
    print(good, 'of', tot); sys.exit(good != tot)
