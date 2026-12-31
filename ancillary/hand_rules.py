"""Checks of the rules that are proved by hand (Sections 6.1 and 6.2), of their solutions, and of Corollary 7.1.
Part 1 compares the rules with exhaustive enumeration up to length n; part 2 consists of exact computations.
    python3 hand_rules.py [n]     (default n=9).      Part 2 requires python-flint, and sympy for {1243,2143} and {1324,2143}."""
import sys
from collections import defaultdict
from check_formulas import table, N0 as N
norm = lambda d: {k: v for k, v in d.items() if v}
def compare(name, res, pats, descents=True):
    T = table(pats); ok = all(norm(res[n]) == norm(T[n]) if descents else sum(res[n].values()) == sum(T[n].values()) for n in range(N + 1))
    print(name, 'ok' if ok else 'FAILED', '(length%s, up to %d)' % (' and descents' if descents else '', N), flush=True); return ok
def run(init, child, extra=None):
    """init: list of (length, state, descents, number); child(state, length): list of (state, new descents); extra: 1+pi, the same format"""
    lev = [defaultdict(int) for _ in range(N + 3)]; out = [{0: 1}]
    for n, s, k, c in init:
        if n <= N: lev[n][s, k] += c
    for n in range(1, N + 1):
        o = defaultdict(int)
        for (s, k), c in list(lev[n].items()):
            o[k] += c
            for z, e in child(s, n): lev[n + 2][z, k + e] += c
            for z, e in (extra(s, n) if extra else []): lev[n + 1][z, k + e] += c
        out.append(o)
    return out
ok = True
# ---------------- Proposition 6.3: {1243,1342}; states (type, e, a, b); the types A, B, C are called U, V, W here
def c66(s, n):
    ty, e, a, b = s; U = ty == 'U'; r = [(('V', 0, j, 2), 2) for j in range(a)]
    r.append((('U', 0, a, b + 2) if U else ('V', e if ty == 'V' else 0, a, b + 1), 2))
    if b == 1: assert ty != 'W'; r.append((('U', 0, a + 1, 2), 1) if U else (('V', 1, a + 1, 1), 0)); return r
    W = ty == 'W'; r.append((('V', 1, a + 1, 1), 1 if W else 0)); r += [(('W', 0, a, i), 1 if W else 0) for i in range(2, b)]
    r.append((('W', 0, a, b), 2 if W else 1 if U else 1 - e)); return r
def x66(s, n): return [(('U', 0, s[2] + 1, 1) if s[3] == 1 else ('W', 0, s[2], s[3]), 0)] if s[0] == 'U' else []
ok &= compare('{1243,1342}', run([(1, ('U', 0, 0, 1), 0, 1), (2, ('U', 0, 0, 2), 1, 1)], c66, x66), ['1243', '1342'])
# ---------------- equations (18), (19): {2134,2143}; states (e, k, word)
def c24(s, n):
    e, k, u = s; return [((1, 0, (e,) + u), 2), ((0, 1, (1,) + u), 1 + k - e)] + [((e, 1, (1,) + u[i + 1:]), 1 - u[i]) for i in range(len(u))]
r = run([(2, (0, 1, ()), 0, 1), (2, (1, 0, ()), 1, 1), (3, (1, 0, (1,)), 2, 1), (3, (0, 1, (1,)), 1, 1)], c24, lambda s, n: [((s[0], 1, ()), 0)]); r[1] = {0: 1}
ok &= compare('{2134,2143}', r, ['2134', '2143'])
# ---------------- Theorem 6.6: {1324,2143}; states (I, forest, covered); forest = tuple of trees, tree = tuple of its subtrees
def c66b(s, n):
    I, Z, cov = s; r = [((1, tuple(() for _ in range(I - 1)) + (((Z,) if cov else ((),)) if True else ()) + (() if cov else Z), True), 0)]
    r += [((j + 1, (), True), 0) for j in range(1, I)] + [((I + 1, Z if cov else (), True), 0)]
    def trees(F):
        for T in F: yield T; yield from trees(T)
    return r + [((I, (T,), False), 0) for T in trees(Z)]
def inc(p):
    n = len(p); r = 1
    while r < n and p.index(n - r + 1 - 1) < p.index(n - r + 1): r += 1
    return r
from check_formulas import INV, contains
R = [(m + 1, (inc((1,) + tuple(v + 1 for v in p)), (), True), 0, 1) for m in range(N) for p in INV[m] if not contains(p, (2, 1, 3))]
ok &= compare('{1324,2143}', run(R + [(2, (1, (), True), 0, 1)], c66b), ['1324', '2143'], False)
# ---------------- Theorem 6.8: the rule for the involutions that are not full, and the statements about the full ones
def numbers(name, p):
    """the label of p, computed from the definition; h=|p| if p is full"""
    n = len(p); top = lambda j: [v for v in p if v > n - j]; Psi = {'a': ((1, 2, 3), (2, 1, 3)), 'b': ((1, 3, 2), (3, 2, 1)), 'c': ((2, 1, 3), (3, 2, 1))}[name]
    h = max(j for j in range(n + 1) if not any(contains(top(j), q) for q in Psi)); pos = lambda r: p.index(n + 1 - r)
    I = max(j for j in range(1, n + 1) if top(j) == sorted(top(j))); C = max(j for j in range(1, n + 1) if top(j) == sorted(top(j))[::-1])
    before = lambda j, a, b: all(pos(i) < pos(r) for i in range(1, j + 1) for r in range(a, b + 1))
    if name == 'a': return (h, C, max(q for q in range(C + 1) if before(q, C + 1, h)))
    if name == 'b': return (h, I)
    return (h, I, max(l for l in range(h - I + 1) if before(I, I + 1, I + l) and all(pos(r + 1) < pos(r) for r in range(I + 1, I + l))))
def ins(p, j):
    m = len(p); k = m + 2 - j; q = [v + 1 if v + 1 < k else v + 2 for v in p]; q.insert(m - j, 1); return (k,) + tuple(q)
def rule(name, l):
    if name == 'a': h, C, q = l; return [(h + 1, C + 1, q + 1)] + [(h + 1, j, 0) for j in range(1, q + 1)] + [(C + 1, j, 0) for j in range(q + 1, C + 1)] + [(j, C, q) for j in range(C + 1, h + 1)]
    if name == 'b': h, I = l; return [(I + 1, j + 1) for j in range(I)] + [(h + 1, I + 1)] + [(j, I) for j in range(I + 1, h + 1)]
    h, I, e = l; return [(I + 1, 1, I)] + [(j + 1, j + 1, 0) for j in range(1, I)] + [(I + e + 1, I + 1, e)] + [(j + 1, I, min(e, j - I)) for j in range(I + 1, h + 1)]
def stays_full(name, p, l, j):
    n = len(p); up = tuple(range(1, n // 2 + 1)); square = n % 2 == 0 and p == tuple(v + n // 2 for v in up) + up
    return {'a': j <= l[-1] and (list(p) != sorted(p)[::-1] or 2 * j <= n), 'b': j == l[1], 'c': j == l[1] and square}[name]
def c72(name):
    def child(s, n):
        if s[0] != 'full': return [(z, 0) for z in rule(name, s)]
        p = s[1]; l = numbers(name, p); r = rule(name, l); assert l[0] == len(p) and len(r) == n + 1
        return [(('full', ins(p, j)) if stays_full(name, p, l, j) else r[j], 0) for j in range(n + 1)]
    return child
def x72(name):
    def one(s, n):
        if s[0] != 'full': return []
        p = s[1]; f = {'a': list(p) == sorted(p)[::-1], 'b': list(p) == sorted(p), 'c': True}[name]
        return [(('full', (1,) + tuple(v + 1 for v in p)) if f else numbers(name, p), 0)]
    return one
for name, pats in (('a', ['1234', '1324']), ('b', ['1243', '1432']), ('c', ['1324', '1432'])):
    ok &= compare('{%s,%s}' % tuple(pats), run([(1, ('full', (1,)), 0, 1), (2, ('full', (2, 1)), 0, 1)], c72(name), x72(name)), pats, False)

# ======================================================================== part 2
import sympy as sp
from exact import E, FE, N as Z, Sys, lam, mono, qroot, root, ser, setup, solve_sparse, sqE
import formulas_exact as fe
def newroot(a):
    z = sqE(a, len(E.ROOT) - 1)
    if z is None: E.ROOT.append(a); z = root(len(E.ROOT) - 1)
    return z
def report(name, good):
    global ok; ok &= good; print(name, 'ok' if good else 'FAILED', flush=True)
def t67():
    """Theorem 6.4: solution of the rule of Proposition 6.3; the integers of the ansatz are a+1 and b (type U, V_1 with b=1) or b-1 (b>=2)"""
    keys = dict(R='', U1='A', U='AA', V1='A', V0='AA', VV='AA', W='AA'); ix = {n: i for i, n in enumerate(keys)}; T = [dict(key=keys[n], tr=[]) for n in keys]
    def tr(s, x, d, g, wh, to, forms): T[ix[s]]['tr'].append(dict(x=x, d=d, g=g, wh=wh, to=ix[to], f=[tuple(f) for f in forms]))
    def low(s):       # the sites j < a
        r = len(keys[s])
        for wh in ('p=1<n', 'p>1<n'): tr(s, 2, 2, 0, wh, 'V0', [[0] * r + [1, 0], [0] * r + [0, 1]])
    def mid(s, d):    # the sites a+i with 2 <= i < b
        for wh in ('p=1<n', 'p>1<n'): tr(s, 2, d, 1, wh, 'W', [[1, 0, 0, 0], [0, 0, 1, 0]])
    tr('R', 1, 0, -1, '-', 'U1', [[0, 1]]); tr('R', 2, 1, -1, '-', 'U', [[0, 1], [0, 1]])
    tr('U1', 1, 0, -1, '-', 'U1', [[1, 0, 1]]); tr('U1', 2, 1, -1, '-', 'U', [[1, 0, 1], [0, 0, 1]]); tr('U1', 2, 2, -1, '-', 'U', [[1, 0, 0], [0, 0, 2]]); low('U1')
    tr('U', 2, 2, -1, '-', 'U', [[1, 0, 0, 0], [0, 1, 0, 2]]); low('U'); tr('U', 2, 0, -1, '-', 'V1', [[1, 0, 0, 1]]); tr('U', 1, 0, -1, '-', 'W', [[1, 0, 0, 0], [0, 1, 0, 0]]); mid('U', 0); tr('U', 2, 1, -1, '-', 'W', [[1, 0, 0, 0], [0, 1, 0, 0]])
    low('V1'); tr('V1', 2, 2, -1, '-', 'VV', [[1, 0, 0], [0, 0, 1]]); tr('V1', 2, 0, -1, '-', 'V1', [[1, 0, 1]])
    for s, e in (('V0', 0), ('VV', 1)): low(s); tr(s, 2, 2, -1, '-', s, [[1, 0, 0, 0], [0, 1, 0, 1]]); tr(s, 2, 0, -1, '-', 'V1', [[1, 0, 0, 1]]); mid(s, 0); tr(s, 2, 1 - e, -1, '-', 'W', [[1, 0, 0, 0], [0, 1, 0, 0]])
    low('W'); tr('W', 2, 2, -1, '-', 'V0', [[1, 0, 0, 0], [0, 1, 0, 1]]); tr('W', 2, 1, -1, '-', 'V1', [[1, 0, 0, 1]]); mid('W', 1); tr('W', 2, 2, -1, '-', 'W', [[1, 0, 0, 0], [0, 1, 0, 0]])
    x, y, t, w = setup(); o = Z(1); u = lam('A', x, y); ui = (u - o).inv()
    be = t * w * u * (o - t * y * ui - t * w).inv(); b1 = t * (be * ui + be) * (o - t * w * u).inv(); h = (o - t * y * (y - o)).inv()
    q2 = -t * be * ui - t * w * b1; q1 = be * ui + t * h * be * ui + t * y * h - t * w * h + t * w * h * b1; qi = (-h * be * ui - y * h).inv(); third = qroot(q2 * qi, q1 * qi, o)
    S = Sys(FE, x, y, [o, u, third], [1, 0, 0], T); eq = S.build(); good, F = solve_sparse(FE, eq, S.var[(0, ())]); report('Theorem 6.4, {1243,1342}:', good and fe.equal(F, '1243 1342'))
def t610():
    """Theorem 6.5: the quartic equation"""
    X, Y, F_, z = sp.symbols('x y F z'); tt = X ** 2
    def conv(e): # rational function of x, y -> element of the field
        n, d = sp.fraction(sp.together(e)); f = lambda p: sum((mono(i, j) * Z(int(c)) for (i, j), c in sp.Poly(sp.expand(p), X, Y).terms()), Z(0)); return f(n) * f(d).inv()
    M = sp.Matrix([[1 - tt * (Y ** 2 * (1 + z) + (1 + z) / z), 0, -tt * Y ** 2 * (1 + z * Y)], [-tt * Y * (1 + z), 1 - tt * (1 + z) / z, -tt * Y ** 2 * (1 + z)], [-tt * (1 + z), -tt * (1 + z) / z, 1 - tt * Y ** 2 * (1 + z)]])
    co = sp.Poly(sp.expand(sp.numer(sp.together(M.det()))), z).all_coeffs(); assert len(co) == 5; Bc, Cc, Dc, Ec = [conv(sp.cancel(c / co[0])) for c in co[1:]]
    x, y, t, w = setup(); o = Z(1); res = conv((X ** 2 * Y - X ** 2 - 2) / (Y * (Y - 1) * (X ** 2 - 1)))          # rational root of the resolvent cubic
    dl = newroot(res * res - Z(4) * Ec); h = Z(2).inv(); p1 = (res + dl) * h; p2 = (res - dl) * h; s1 = (Bc * p1 - Dc) * (p2 - p1).inv(); s2 = -Bc - s1
    assert (s1 * s2 + p1 + p2 - Cc).zero(); K = []
    for s, p in ((s1, p1), (s2, p2)):
        d = newroot(s * s - Z(4) * p)
        for l in ((s + d) * h, (s - d) * h):
            try: c = ser(l, 2, 4)
            except AssertionError: continue
            if c[0] == 0: K.append(l)
    assert len(K) == 2; V = []
    for k in K:
        l = o + k; ki = k.inv(); m = [[o - t * (w * l + l * ki), Z(0), -t * w * (o + k * y)], [-t * y * l, o - t * l * ki, -t * w * l], [-t * l, -t * l * ki, o - t * w * l]]
        a = -m[0][2] * m[0][0].inv(); b = -(m[1][0] * a + m[1][2]) * m[1][1].inv(); assert (m[2][0] * a + m[2][1] * b + m[2][2]).zero(); V.append((a, b, o))
    e = [x - t * (o + k) * k.inv() for k in K]; a11, a12, a21, a22 = V[0][0] * e[0], V[1][0] * e[1], V[0][1] * e[0], V[1][1] * e[1]; D = (a11 * a22 - a12 * a21).inv(); c = [(a12 - a22) * D, (a21 - a11) * D]
    F = o + x + sum((c[i] * (t * V[i][0] + t * y * V[i][2] + (o + K[i]) * (x * t * w * V[i][2] + x * t * y * V[i][0])) for i in (0, 1)), Z(0))
    g = X ** 2 * Y + X * Y + X - 1; f = [X ** 4 * Y ** 2 * (Y - 1) - X ** 2 * (Y + 1) * (Y ** 2 - 1) + 2 * X * (Y ** 2 + 1) - Y + 1, g * (X ** 4 * Y ** 2 * (Y - 1) - X ** 2 * (Y ** 3 + 3 * Y ** 2 - Y - 1) + 2 * X * (2 * Y ** 2 - Y + 1) - 3 * Y + 1),
        -Y * g * (X ** 4 * Y * (2 * Y - 1) - X ** 3 * (Y - 1) ** 2 - 3 * X ** 2 * Y * (Y + 1) + 2 * X * (3 * Y - 1) - 3), Y * (X ** 2 * Y - 3 * X * Y + X + 1) * g ** 2, X * Y ** 2 * g ** 2]
    tot = Z(0)
    for q in reversed(f): tot = tot * F + conv(q)
    return tot.zero()
def t611():
    """Theorem 6.6: the solution of the equations, and the value of F; everything is a rational function of c, or of v with x=v/(1+v^2), c=1+v^2"""
    c, A, B, s = sp.symbols('c A B s'); t = (c - 1) / c ** 2; s0 = c ** 2 / (c ** 2 - c + 1); De = 2 - 2 * c + 2 * c ** 2 - c ** 3; zero = lambda e: sp.simplify(sp.together(e)) == 0
    # A = c^I, B = c^d, s = s0^d
    v = lambda A: (c * A - c ** 3 + c ** 2) / De; f = lambda A, B, s: (c - 1) / (c * De) * (c * B + (A - c ** 2 + c - 1) * s); g = lambda A, B, s: (c - 1) / De * (c * B + (A - c) * s)
    geo = lambda q, Q: q * (Q - 1) / (q - 1); I = sp.Symbol('I')
    sv = (c * geo(c, c * A) + (c ** 2 - c ** 3) * (I + 1)) / De; sf = (c - 1) / (c * De) * (c * geo(c, B) + (A - c ** 2 + c - 1) * geo(s0, s))
    good = [v(A) - 1 - t * (sv + I * g(c, c, s0)), f(A, B, s) - t * (g(c, B, s) + v(A) + sf), g(A, B, s) - t * (g(c, c * B, s0 * s) + g(c * A, B, s) + v(A) + sf)]
    V = sp.Symbol('v'); x = V / (1 + V ** 2); cc = 1 + V ** 2; T = x ** 2; Au = lambda u: T * (1 - T) * cc * u / (1 - T * u); gam = lambda u: x * u / (1 - x * u) + T * u + x * Au(u) / ((1 - x) * (1 - x - T * cc))
    F = 1 + (cc * gam(cc) - (cc ** 3 - cc ** 2) * gam(1)) / De.subs(c, cc); r = (1 - V ** 2) / (1 + V ** 2)
    good.append(F - ((1 - x) * (1 - 6 * x ** 2 + 8 * x ** 4 + 4 * x ** 5) - x ** 3 * (1 - 2 * x ** 2) * (1 - r)) / ((1 - 2 * x) * (1 - 6 * x ** 2 + 8 * x ** 4 - 4 * x ** 6)))
    return all(zero(e) for e in good)
def c63():
    """Corollary 7.1 and the example of Section 3.5"""
    def at1(name): return fe.FORMULA[name](fe.env(1)).e
    E.ROOT.clear(); x = mono(1, 0); o = Z(1); t = x * x; c = (o - newroot(o - Z(4) * t)) * (Z(2) * t).inv(); q = o - t + t * c; p = (q - newroot(q * q - Z(4) * t * c)) * (Z(2) * t * c).inv()
    F = (Z(2) * (o - x) * (o - x) * (o - x) - x * t * c - x * (Z(2) - Z(4) * x + t) * p + x * t * (o - x) * c * p) * ((o - Z(2) * x) * (Z(2) - Z(6) * x + Z(4) * t - x * t)).inv()
    a = all((at1(n) - F).zero() for n in ('1234 1342', '1243 1342', '1324 1342')); b = (at1('1342 2134') - at1('1342 2143')).zero()
    E.ROOT.clear(); y = mono(0, 1); w = y * y; l = qroot(t * w, -(o - t + t * w), o); d = fe.equal((o - t * w * l) * (o - x - t * y * (o + y) * l).inv(), '2413 4231'); return a and b and d
def t73():
    """{1243,1432}: equation (22) up to length 14; equation (23) and the identities of the proof as rational functions; Theorem 6.9 against the numbers given by the rule up to length 40"""
    m = 40; lab = [defaultdict(int) for _ in range(m + 3)]; x, u, v, z, s, b, a, G1, G2 = sp.symbols('x u v z s b a G1 G2')
    for n in range(1, m + 1):
        for l in [(n, n)] + [(n, n - k) for k in range(1, n // 2 + 1)]:   # the full involutions
            if l[1] < n: lab[n + 1][l] += 1
            for j, c in enumerate(rule('b', l)):
                if j != l[1]: lab[n + 2][c] += 1
        for l, k in list(lab[n].items()):
            for c in rule('b', l): lab[n + 2][c] += k
    full = [[(n, n)] + [(n, n - k) for k in range(1, n // 2 + 1)] for n in range(m + 1)]
    num = [1] + [len(full[n]) + sum(lab[n].values()) for n in range(1, m + 1)]
    pol = lambda n, U, V: sum((c * U ** h * V ** I for (h, I), c in lab[n].items()), sp.Integer(0)) + sum(U ** h * V ** I for h, I in full[n]) if n > 0 else sp.Integer(0)
    good = []
    for n in range(1, 15):
        H = lambda k: sum(u ** h * v ** I for h, I in full[k]) if k > 0 else 0; B = lambda k: sum(u ** h * v ** I for h, I in full[k] if I < h) if k > 0 else 0
        r = H(n) - u * v * H(n - 2) + B(n - 1) + u * v * (pol(n - 2, 1, u * v) - pol(n - 2, 1, u)) / (v - 1) + u * v * pol(n - 2, u, v) + u * (pol(n - 2, u, v) - pol(n - 2, 1, u * v)) / (u - 1)
        good.append(sp.expand(sp.expand((pol(n, u, v) - r) * (u - 1) * (v - 1), deep=True)) == 0 or sp.cancel(sp.together(pol(n, u, v) - r)) == 0)
    zero = lambda e: sp.cancel(sp.together(e)) == 0
    t = x ** 2; U = (1 - t * z) / (1 - t - t * z); V = z / U; B = t * U ** 2 * V / ((1 - t * U ** 2 * V) * (1 - x * z)); H = x * z / (1 - x * z) + B; r = x * z * (1 - t * z) / ((1 - x * z) * (1 - x - t * z))
    e = (1 - t * z) * H + x * B + t * (z * (G1 - G2) / (V - 1) - U * G1 / (U - 1))           # G1=G(z), G2=G(phi(z)); the coefficient of Gamma(u,v) is zero
    good += [zero(1 - t * z - t * U / (U - 1)), zero(e * (1 - z + t * z ** 2) / (1 - t * z) - (t * z * G2 + (1 - z + t * z ** 2) * r - (1 - (1 - t) * z + t * z ** 2) * G1))]
    q = s ** 2; X = s / (1 + q); ze = lambda b: (1 + q) * (q - b) / (q * (1 - b)); A = lambda b: (1 - q) * (1 - q ** 2) * b / (q * (1 - b) * (q - b)); R = (q - b) * (1 - q * b) / ((1 - s) ** 2 * (s + b) * (1 + s * b)); S = {x: X, z: ze(b)}
    good += [zero(U.subs(S) - ze(q ** 2 * b)), zero(((1 - z + t * z ** 2) / (t * z)).subs(S) - A(b)), zero(r.subs(S) - R), ze(q ** 2).cancel() == 1, zero(A(q ** 2) - 1)]
    K = -(q ** 2 + q * a ** 2) / a; good.append(zero(1 + A(b) - (1 - b / a) * (1 - a * b / q) / ((1 - b) * (1 - b / q)) - (1 - 2 * q - 2 * q ** 2 + q ** 3 - K) * b / (q * (1 - b) * (q - b))))
    import check_formulas as cf
    old = cf.N0, cf.N; cf.N0, cf.N = m, m + 16; f = cf.f73(None); good.append(f.c[:m + 1] == num); cf.N0, cf.N = old
    return all(good)
if __name__ == '__main__':
    t67(); report('Theorem 6.5, {1243,2143}:', t610()); report('Theorem 6.6, {1324,2143}:', t611()); report('Corollary 7.1 and Section 3.5:', c63()); report('Theorem 6.9, {1243,1432}:', t73())
    print('all ok' if ok else 'FAILURES'); sys.exit(not ok)
