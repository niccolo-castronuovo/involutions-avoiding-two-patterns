"""The class {1432,2143}, with descents: exact proof of its generating function F(x,y).

The rule rules/1432_2143.txt gives equations for the series D(T(n_1,...)) of its 39 types.  We verify that they are satisfied by
        D(T(n_1,...)) = xi_1 U_T(lambda_1) + xi_2 U_T(lambda_2) + xi_3 U_T(lambda_3) + W_T ,
where lambda_i, xi_i are as in the theorem on this class, U_T(lambda) is a combination of 1, n, theta^n, lambda^n (for each group)
with coefficients in Q(x,y)(lambda), and W_T is a similar combination without lambda, with coefficients in Q(x,y).
For most types U_T is one of the functions A, B0, B1 defined below and W_T=0; for the types whose involutions can be followed by a
fixed point, U_T and W_T are computed by linear algebra.  The three lambda_i belong to two fields: K1 (lambda_1; lambda_2 is
conjugate to it over Q(x,y)) and K3 (lambda_3).  After the substitution every equation becomes
        xi_1 g(lambda_1) + xi_2 g(lambda_2) + xi_3 g(lambda_3) = r     with r in Q(x,y),
and it holds if it is a combination with coefficients in Q(x,y) of the three equations that define the xi_i.  This is checked by
comparing the components of g(lambda_1) and g(lambda_3) with respect to bases of K1 and K3 over Q(x,y).  Requires python-flint."""
import itertools, sys, time
from exact import E, FE, N, Q, Q0, Q1, Sys, load, mono, qroot, root, setup, sq
TYPES = {5: 'A 1 1', 9: 'A 2 1', 10: 'A 1 2', 12: 'B1 1 0', 13: 'A 2 0', 14: 'A n 1', 15: 'A 1 n+1', 16: 'A m n+1', 18: 'B1 2 0', 19: 'B1 1 1', 20: 'A 2 2',
         21: 'A n 0', 22: 'B1 n 0', 23: 'B1 1 n+1', 24: 'A 2 n+1', 25: 'B1 n 1', 26: 'B1 m n+1', 27: 'B0 1 0', 28: 'B1 2 1', 29: 'A n 2', 30: 'B0 1 1',
         31: 'B0 1 n+1', 32: 'B1 2 n+1', 33: 'B0 n 0', 34: 'B0 n 1', 35: 'B0 m n+1', 36: 'B0 2 0', 37: 'B0 2 1', 38: 'B0 2 n+1'}
        # type of the rule -> name, I, l;  n, m are the sizes of the first and of the second group of arbitrary size
def functions(x, y, t, w, l):
    """coefficients of the functions A(I,l), B0(I,l), B1(I,l): dictionaries e -> c for c*e*lambda^I, e in 1, l, theta^l"""
    o = N(1); q = o - t * l; qi = q.inv(); th = (o + (y - o) * t) * (o - t).inv(); f = t * w * qi; R = t * w * (o + (y - o) * t * l) * qi
    d = y * t * t * l * R * ((o - t) * q - y * t * t * l).inv(); a = t * qi * ((o - y) * d * (o - t).inv() - y * l * f)
    b = R * ((o + (y - o) * t) * q).inv(); c = t * y * d * ((o - t) * q).inv(); u = (o - t).inv(); ti = th.inv()
    e1 = l * (l - o).inv(); e2 = l * (l - th).inv()
    assert (a * e1 + b * e2 * th + c * e1 * e1 - o).zero()                                    # the equation for lambda
    def val(name, l0):   # value for l = l0 (number), or for l = n+1 with n generic
        if name == 'A': g = (a, c, b)
        elif name == 'B0': g = (N(0), N(0), R * u * u * ti)
        else: g = (d * u, N(0), R * u * u * ti)
        if l0 == 0: return [({'A': f, 'B0': R * u, 'B1': (R + d) * u}[name], '1')]
        if l0 == 'n+1': return [(g[0] + g[1], '1'), (g[1], 'n'), (g[2] * th, 'th')]
        p = o
        for _ in range(l0): p = p * th
        return [(g[0] + g[1] * N(l0) + g[2] * p, '1')]
    G = x * l * (o - x * l).inv() + x * y * t * l * ((o - x) * (o - x * l) * (o - t * l)).inv()
    rel = [b * e2, c * e1, a * e1 + c * e1 * e1]                                              # the equations for the xi_i: 0, 0, 1/(tw)
    return val, th, rel, t * y * f * l + R * G
def equations(K):
    """substitutes U_T(lambda) for lambda=lambda_1 (K=1) or lambda_3 (K=3); returns the remaining equations as pairs (coefficients of
    the unknown numbers without lambda, g), and the corresponding pair for F"""
    x, y, t, w = setup(); o = N(1)
    if K == 1:
        g = (o - t) * (o + (y - o) * t); h = (o + (y - o) * t * t) * (N(2) - (w - y + N(2)) * t)
        k = o - w * t - (w - N(2) * y + N(2)) * t * t + N(2) * w * t * t * t + (o - y) * (o - y) * (o + w) * t * t * t * t
        ti = t.inv(); r = t * sq((h * h - N(4) * g * k) * ti * ti); l = qroot(t, -(h + r) * (N(2) * g).inv(), o)
    else: l = qroot(t * (o - t), -(o + (w - o) * t * t), o - t)
    val, th, rel, Ff = functions(x, y, t, w, l); T = load('1432 2143')
    S = Sys(FE, x, y, [o, th, l], [1, 0, 0], T); B = {'1': 0, 'n': 1, 'th': 2, 'l': 3}; assert S.B == [(0, 0), (0, 1), (1, 0), (2, 0)]
    # known values
    known = {}
    for i, t_ in enumerate(T):
        st = S.stars[i]
        for b in itertools.product(range(4), repeat=len(st)):
            if sum(z == 3 for z in b) > 1: known[(i, b)] = N(0)                               # no products of two powers of lambda
        if i not in TYPES: continue
        name, I, l0 = TYPES[i].split(); n = len(st)
        for b in itertools.product(range(4), repeat=n): known[(i, b)] = N(0)
        for c, e in val(name, l0 if l0 == 'n+1' else int(l0)):
            if l0 == 'n+1': b = (B[e],) + (() if I.isdigit() else (3,))
            else: b = () if I.isdigit() else (3,)
            assert len(b) == n
            if I.isdigit():
                for _ in range(int(I)): c = c * l
            known[(i, b)] = c
    # equations: comparison of the coefficients of the terms, as in the method build of the class Sys, but with their names
    eqs = S.build_named(); one, rest = [], []
    for key, e in eqs:
        d = {}; g = N(0); r = N(0)
        for v, c in e.items():
            if v == -1: r = r - c
            elif v in known: g = g + c * known[v]
            else: d[v] = c
        (one if any(u[1] for u, k in key) else rest).append((d, g, r))
    # terms with a power of lambda: linear equations for the unknown coefficients in the field K
    sol = gauss([(d, -g) for d, g, r in one if d or not g.zero()]); assert all(r.zero() for _, _, r in one)
    out = []
    for d, g, r in rest:
        dd = {}
        for v, c in d.items():
            if 3 in v[1]: g = g + c * sol[v]
            else: dd[v] = c
        out.append((dd, g, r))
    # F = 1 + x D(1) + ... is the value for the empty involution, which is an unknown number of type 0
    return out, rel, Ff, (t * w).inv()
def gauss(rows):
    """solves linear equations (dictionary, right-hand side) over a field; the solution must exist and be unique"""
    rows = [(dict(d), g) for d, g in rows]; piv = []
    while rows:
        rows.sort(key=lambda r: len(r[0])); d, g = rows.pop(0)
        if not d: assert g.zero(); continue
        v = next(iter(d)); iv = d[v].inv(); d = {u: c * iv for u, c in d.items()}; g = g * iv; new = []
        for e, h in rows:
            if v in e:
                c = e.pop(v); h = h - c * g
                for u, z in d.items():
                    if u != v:
                        s = e.get(u, N(0)) - c * z
                        if s.zero(): e.pop(u, None)
                        else: e[u] = s
            new.append((e, h))
        rows = new; piv.append((v, d, g))
    sol = {}
    for v, d, g in reversed(piv):
        for u, c in d.items():
            if u != v: g = g - c * sol[u]
        sol[v] = g
    return sol
def main():
    t0 = time.time(); a = equations(1); n1 = len(E.ROOT); b = equations(3); n3 = len(E.ROOT); assert (n1, n3) == (2, 1)
    k1 = [frozenset(s) for s in ((), (0,), (1,), (0, 1))]; k3 = [frozenset(), frozenset((0,))]
    comp = lambda g, h, r: [r] + [E(g.c.get(s, Q0)) for s in k1] + [E(h.c.get(s, Q0)) for s in k3]
    # rows: unknown numbers without lambda | right-hand side r - xi_1 g(lambda_1) - xi_2 g(lambda_2) - xi_3 g(lambda_3), as a vector of length 7
    rows = []
    for (d, g, r), (d2, g2, r2) in zip(a[0], b[0]):
        assert set(d) == set(d2) and all((d[v] - d2[v]).zero() for v in d) and (r - r2).zero(); rows.append((dict(d), comp(-g, -g2, r)))
    rel = [comp(g, h, N(0) if i < 2 else -a[3]) for i, (g, h) in enumerate(zip(a[1], b[1]))]   # sum xi_i rel(lambda_i) - (0, 0, 1/(tw)) = 0
    # the vectors rel span the zero vectors: reduced echelon form
    ech = []
    def reduce(v):
        v = list(v)
        for p, q in ech:
            if not v[p].zero(): c = v[p]; v = [z - c * u for z, u in zip(v, q)]
        return v
    for q in rel:
        q = reduce(q); p = next(i for i in range(7) if not q[i].zero()); iv = q[p].inv(); q = [z * iv for z in q]
        ech = [(p2, [z - q2[p] * u for z, u in zip(q2, q)]) for p2, q2 in ech] + [(p, q)]
    rows = [(d, reduce(v)) for d, v in rows]; piv = {}; checked = 0; nr = len(rows)
    while rows:
        rows.sort(key=lambda r: len(r[0])); d, v = rows.pop(0)
        if not d: assert all(z.zero() for z in v), 'the equations are not satisfied'; checked += 1; continue
        u = next((z for z in d if z != (0, ())), next(iter(d))); iv = d[u].inv(); d = {z: c * iv for z, c in d.items()}; v = [z * iv for z in v]; new = []
        for e, h in rows:
            if u in e:
                c = e.pop(u); h = [p - c * q for p, q in zip(h, v)]
                for z, c2 in d.items():
                    if z != u:
                        s = e.get(z, N(0)) - c * c2
                        if s.zero(): e.pop(z, None)
                        else: e[z] = s
            new.append((e, h))
        rows = new; piv[u] = (d, v)
    d, F = piv[(0, ())]; assert set(d) == {(0, ())}
    good = all(z.zero() for z in reduce([p - q for p, q in zip(F, comp(a[2], b[2], N(1)))]))
    print('{1432,2143}: %d equations without lambda, %d of them used to compute numbers, the other ones are satisfied; F equal to the formula: %s, %.0fs' % (nr, nr - checked, good, time.time() - t0))
    return good
if __name__ == '__main__': sys.exit(not main())
