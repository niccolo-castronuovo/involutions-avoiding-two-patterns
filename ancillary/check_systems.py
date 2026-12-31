"""Finite systems of equations (Section 6.3 of the paper).   python3 check_systems.py [n]   (default n=9)
The 38 systems belong to the five classes of Section 6.3 and to 33 of the 54 classes of Section 5.
For each class the program reads the system of equations in the folder systems/ (the format is explained at
the beginning of search_states.cpp) and
 - compares the first series of the system with the exhaustive enumeration up to length n, for several values of y;
 - solves the system exactly, and verifies that the solution satisfies all the equations and that every series of the solution is a
   power series in x without constant term (hence it is the solution that counts the configurations);
 - compares the solution with the formula of the paper (transcribed in check_formulas.py), as functions of x and y.
   For {1243,3214}, {1243,4231}, {1324,4231} the function F(x,y) is compared with the file systems/rational_functions.txt, and
   F(x,1) with the formula of the paper.
The file for {1234,1432} contains the system of the symmetric class {1234,3214}.
Requires python-flint, and sympy for {1342,1432}."""
import os, sys, time
import check_formulas as cf
from exact import E, Q, Q0, Q1, X, Y, ONE, ZERO, ctx, mono, padd, solve, check_solution, positive, ladd, lmul, linv, lpoly
from formulas_exact import C, env, env0, FORMULA
from degrees import LEN
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'systems')
RATIONAL = ['1243 3214', '1243 4231', '1324 4231']
CLASSES = ['1234 1432', '1234 2143', '1432 2341', '2143 2341', '1342 3214', '1342 2143', '1342 1432', '1243 2431', '1324 2431'] + RATIONAL
CLASSES += ['1234 2413', '1234 2431', '1234 3421', '1234 4231', '1243 2413', '1243 3241', '1243 3421', '1324 2413', '1324 3421', '1342 2413', '1342 2431', '1342 3241', '1342 3421', '1342 4231', '1432 2413', '2143 2413', '2143 2431', '2143 3421', '2143 4231', '2341 2413', '2341 2431', '2341 3421', '2341 4231', '2413 2431', '2413 3421', '2413 4231']
def load(name):
    L = open(os.path.join(D, name.replace(' ', '_') + '.txt')).read().split('\n'); S = []
    for l in L[1:int(L[0]) + 1]:
        ch = []
        for z in l.split(' |')[0].split()[3:]:
            xd, c = z.split(':'); a, d = xd.split('/'); ch.append((int(a), int(d), [int(q) for q in c.split(',')] if c else []))
        assert all(a >= 1 for a, d, c in ch); S.append(ch)
    return S
def coefficients(S, n, y):
    """coefficients of 1 + Y_0 up to x^n, for an integer y"""
    Y = [[0] * (n + 1) for _ in S]
    def conv(c, m):
        if not c: return int(m == 0)
        if len(c) == 1: return Y[c[0]][m] if m > 0 else 0
        return sum(Y[c[0]][i] * conv(c[1:], m - i) for i in range(1, m))
    for m in range(1, n + 1):
        for s, ch in enumerate(S): Y[s][m] = sum(y ** d * conv(c, m - a) for a, d, c in ch if m >= a)
    return [1] + Y[0][1:]
class System:
    """the system in the form expected by exact.solve, which returns 1 plus the series 'Aroot'"""
    def __init__(s, S): s.S = S; s.I_ = ['root']
    def equations(s):
        eq = {'Aroot': {('s000',): E(Q1)}}
        for k, ch in enumerate(s.S):
            p = {}
            for a, d, c in ch: p = padd(p, {tuple(sorted('s%03d' % z for z in c)): mono(a, d)})
            eq['s%03d' % k] = p
        return eq
def cubic_case(S):
    """{1342,1432}: the computation is done modulo the cubic equation satisfied by p.  For x=0 this equation is p-1=0, hence it has
    exactly one solution that is a power series in x, and p(0)=1"""
    import sympy as sp
    x, y, p = sp.symbols('x y p'); t = x ** 2; w = y ** 2; n = len(S); Y = sp.symbols('Y0:%d' % n)
    eq = [sp.expand(sum(x ** a * y ** d * sp.prod([Y[z] for z in c]) for a, d, c in ch) - Y[s]) for s, ch in enumerate(S)]
    eq = [e.subs(Y[4], (p - 1) / w) for e in eq]                     # the state 4 has the series (p-1)/y^2
    rest = [Y[k] for k in range(n) if k != 4]; sol = sp.solve([eq[k] for k in range(n) if k != 4], rest, dict=True); assert len(sol) == 1
    sol = sol[0]; cub = sp.Poly(sp.expand((p - 1) * (1 - t * p ** 2 + t ** 2 * (1 - y) ** 2 * p * (p - 1)) - t * w * p), p)
    F = (p + y - 1) * (1 - t * p ** 2 + t * (1 - y) * p * (1 - x + x * p)) / (y * (1 - x * p - t * y * p - 2 * t * p * (p - 1) + x * t * (1 - y) * p * (p - 1)))
    G = 1 + sol[Y[0]]; sol[Y[4]] = (p - 1) / w; L = [sp.together(e.subs(sol)) for e in eq] + [sp.together(G - F)]     # these must be zero
    zero = lambda a: sp.rem(sp.Poly(sp.expand(sp.numer(a)), p), cub).is_zero
    coprime = lambda a: sp.degree(sp.gcd(sp.Poly(sp.expand(sp.denom(sp.together(a))), p), cub), p) == 0
    terms = {z: [[(int(i), int(j), int(k), int(c)) for (i, j, k), c in sp.Poly(sp.expand(g), x, y, p).terms()] for g in sp.fraction(sp.together(sol[z]))] for z in Y}
    def expansion(z, prec):
        A = lambda *t: lpoly(t, prec); mul = lambda *a: a[0] if len(a) == 1 else lmul(a[0], mul(*a[1:])); one = A((0, 0, 1)); P = one
        for _ in range(prec):                                         # p = 1 + x^2 y^2 p/(1 - x^2 p^2 + x^4 (1-y)^2 p (p-1))
            den = ladd(ladd(one, mul(A((2, 0, -1)), P, P)), mul(A((4, 0, 1), (4, 1, -2), (4, 2, 1)), P, ladd(P, A((0, 0, -1)))))
            P = ladd(one, mul(A((2, 2, 1)), P, linv(den)))
        def value(T):
            r = None
            for k in range(max(q[2] for q in T), -1, -1):
                c = A(*[(i, j, a) for i, j, h, a in T if h == k]); r = c if r is None else ladd(lmul(r, P), c)
            return r
        return lmul(value(terms[z][0]), linv(value(terms[z][1])))
    return all(map(zero, L)) and all(map(coprime, L + list(sol.values()))) and all(positive(lambda prec: expansion(z, prec)) for z in Y)
def archive(name):
    """the function F(x,y) in the file systems/rational_functions.txt"""
    L = open(os.path.join(D, 'rational_functions.txt')).read().split('\n'); i = L.index('{%s}' % name.replace(' ', ','))
    a, b = [eval(L[k].split('=', 1)[1].replace('^', '**'), dict(x=X, y=Y)) for k in (i + 2, i + 3)]; return Q(a, b)
def at_y1(q):
    p = lambda a: sum((ctx.constant(int(c)) * X ** int(m[0]) for m, c in a.terms()), ZERO)
    return Q(p(q.n), p(q.d))
if __name__ == '__main__':
    good = 0; n = cf.N0
    for name in CLASSES:
        S = load(name); T = cf.table(name.split()); t0 = time.time()
        a = all(coefficients(S, n, v) == [sum(c * v ** k for k, c in d.items()) for d in T] for v in range(1, n + 1))
        if name == '1342 1432': b = cubic_case(S)
        else:
            f, val, eq = solve(System(S)); b = check_solution(val, eq)
            if name in RATIONAL: q = archive(name); b = b and (f - E(q)).zero() and (C(LEN['LEN'][name](env0(1).x)).e - E(at_y1(q))).zero()
            else: b = b and (C(FORMULA[name](env())).e - f).zero()
        good += a and b
        print(name, '%d equations,' % len(S), 'enumeration up to length %d:' % n, 'ok' if a else 'FAILED', '| solution:', 'ok' if b else 'FAILED', '%.0fs' % (time.time() - t0), flush=True)
    print(good, 'of', len(CLASSES)); sys.exit(good != len(CLASSES))
