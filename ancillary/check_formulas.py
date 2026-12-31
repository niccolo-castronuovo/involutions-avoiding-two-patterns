"""Check of the generating functions of the paper against exhaustive enumeration.
Every formula is transcribed from the statements of the paper (Theorems 5.2, 5.3, 5.4, 5.5, 5.6, 6.4, 6.5, 6.6, 6.9, 6.10 and Remark 5.7). For several integer values of y the
series are expanded in x and compared with the joint distribution of length and descents.
Usage: python3 check_formulas.py [maximal length, default 9]"""
import sys
from fractions import Fraction as Fr
from itertools import combinations
from math import isqrt
N0 = int(sys.argv[1]) if len(sys.argv) > 1 else 9   # length up to which the series are compared
N = N0 + 16                                           # working precision (divisions by powers of x lose some terms)

# ---------- truncated power series in x ----------
class S:
    def __init__(s, c): s.c = (list(c) + [Fr(0)] * (N + 1))[:N + 1]
    def __add__(a, b): b = S1(b); return S([p + q for p, q in zip(a.c, b.c)])
    __radd__ = __add__
    def __neg__(a): return S([-p for p in a.c])
    def __sub__(a, b): return a + (-S1(b))
    def __rsub__(a, b): return S1(b) - a
    def __mul__(a, b):
        b = S1(b); r = [Fr(0)] * (N + 1)
        for i, p in enumerate(a.c):
            if p:
                for j in range(N + 1 - i): r[i + j] += p * b.c[j]
        return S(r)
    __rmul__ = __mul__
    def inv(a):
        r = [Fr(0)] * (N + 1); r[0] = 1 / a.c[0]
        for n in range(1, N + 1): r[n] = -sum(a.c[k] * r[n - k] for k in range(1, n + 1)) * r[0]
        return S(r)
    def __truediv__(a, b):
        b = S1(b); k = next(i for i, v in enumerate(b.c) if v)
        assert not any(a.c[:k])
        return S(a.c[k:]) * S(b.c[k:]).inv()
    def __rtruediv__(a, b): return S1(b) / a
    def __pow__(a, n):
        r = S1(1)
        for _ in range(n): r = r * a
        return r
def S1(v): return v if isinstance(v, S) else S([Fr(v)])
def sq(a): # square root of a series whose constant term is a rational square
    a = S1(a); q = a.c[0]; r = [Fr(isqrt(q.numerator), isqrt(q.denominator))]; assert r[0] * r[0] == q
    for n in range(1, N + 1): r.append((a.c[n] - sum(r[k] * r[n - k] for k in range(1, n))) / (2 * r[0]))
    return S(r)
def fix(f, z=1):
    a = S1(z)
    for _ in range(N + 3): a = f(a)
    return a
def fixn(f, *z):
    a = [S1(v) for v in z]
    for _ in range(N + 3): a = f(*a)
    return a

# ---------- exhaustive enumeration ----------
def involutions(n):
    if n == 0: yield (); return
    for p in involutions(n - 1): yield tuple(v for v in p) + (n,)
    if n > 1:
        for p in involutions(n - 2):
            for a in range(1, n):
                q = [v + (v >= a) for v in p]; q.insert(a - 1, n); yield tuple(q) + (a,)
def contains(p, t):
    k = len(t)
    def rec(i, start, ch):
        if i == k: return True
        for a in range(start, len(p)):
            if all((ch[j] < p[a]) == (t[j] < t[i]) for j in range(i)) and rec(i + 1, a + 1, ch + [p[a]]): return True
        return False
    return rec(0, 0, [])
INV = {n: list(involutions(n)) for n in range(N0 + 1)}
def table(pats):
    T = [tuple(map(int, q)) for q in pats]; T += [tuple(t.index(i) + 1 for i in range(1, 5)) for t in T]; T = sorted(set(T)); out = []
    for n in range(N0 + 1):
        d = {}
        for p in INV[n]:
            if any(contains(p, t) for t in T): continue
            k = sum(p[i] > p[i + 1] for i in range(n - 1)); d[k] = d.get(k, 0) + 1
        out.append(d)
    return out

F = {}
def cl(name):
    def deco(f): F[name] = f; return f
    return deco
class E: pass
def env(yv):
    e = E(); y = e.y = Fr(yv); w = e.w = y * y; x = e.x = S([0, 1]); t = e.t = x * x
    e.d = t / (1 - t * w); e.i = t / (1 - t); e.e = x / (1 - x * y); e.h = x / (1 - x)
    e.L = 1 / (1 - e.e); e.Lh = 1 / (1 - e.d); e.k = e.e / (1 - x); e.kh = e.d / (1 - t)
    e.Phi = lambda A, B: y * A * (1 - y + y * B)
    e.lin = lambda c, A: (c + y * (1 - y) * A) / (1 - w * A)          # the solution of X = c + Phi(A, X)
    e.N = (1 - t - t * w - sq((1 - t - t * w) ** 2 - 4 * t * t * w)) / (2 * t * w)
    e.J = (sq((1 - t * (1 - y) ** 2) * (1 + x + x * y) / (1 - x - x * y)) - 1 - x + x * y) / (2 * x * y)
    e.R = (1 + e.h + y * (1 - y) * e.i) / (1 - w * e.i)
    r1 = sq((1 - (1 + y) * t) ** 2 - 4 * y * t * t)
    e.nu = (1 + (1 - y) * t - r1) / (2 * t); e.P = (1 - (1 - y) * t - r1) / 2; e.La = e.P / (y * t)
    e.M = (sq(((1 + x) ** 2 - t * y) / ((1 - x) ** 2 - t * y)) - 1) / (2 * x)
    e.r0 = sq((1 - t * y + t * w) ** 2 - 4 * t * w); e.U0 = (1 - t * y + t * w - e.r0) / (2 * t * w)
    e.A0 = (1 + t * t * w * (1 - y) ** 2 - (1 + t * y - t * w) * e.r0) / (2 * w)
    e.P0 = (1 - t * y - t * w - 2 * t * t * y ** 3 * (1 - y) - e.r0) / (2 * t * w * w * (1 + t * y - t * w))
    e.K = 1 - 1 / y + (sq(((1 + x * y) ** 2 - t * y) / ((1 - x * y) ** 2 - t * y)) - 1) / (2 * x * w)
    return e
A_ = lambda e: (e.x, e.y, e.w, e.t, e.d, e.i, e.e, e.h, e.k, e.kh, e.L, e.Lh, e.N, e.J, e.Phi)
s143 = lambda G, x: 1 / (1 - x) + (G - x) / ((1 - x) * (1 - x))

# ---------- Theorem 5.2, first part ----------
@cl('2341 2413')
def _(g): x,y,w,t,d,i,e,h,k,kh,L,Lh,Nn,J,Phi=A_(g); A=t+d*d; B=(1+x+e*e+y*(1-y)*A)/(1-w*A); return 1/(1-x-Phi(A,B))
@cl('2413 2431')
def _(g): x,y,w,t,d,i,e,h,k,kh,L,Lh,Nn,J,Phi=A_(g); return 1/(1-x-Phi(t*(1+Nn),J))
@cl('2413 3421')
def _(g): x,y,w,t,d,i,e,h,k,kh,L,Lh,Nn,J,Phi=A_(g); return 1/(1-(x+y*i+w*t*(L-1)))
@cl('2413 4231')
def _(g): x,y,w,t,d,i,e,h,k,kh,L,Lh,Nn,J,Phi=A_(g); return 1/(1-(x+y*(1-t*w)*Nn*(1+y*e)))
def Aab(g, a, b): return (1+a*g.w-sq((1+a*g.w)**2-4*a*b*g.w))/(2*b*g.w)
@cl('2143 2413')
def _(g): x,y,w,t=g.x,g.y,g.w,g.t; A=Aab(g,t/(1-t),1/(1-t)**2); return (1-x+y*(1-y)*A)/((1-x)**2-w*A)
@cl('1342 2413')
def _(g): x,y,w,L=g.x,g.y,g.w,g.L; A=Aab(g,g.t*g.Lh,g.Lh); return (1+x*L+y*(1-y)*L*A)/(1-w*L*A)
@cl('1432 2413')
def _(g): x,y,w,t,i=g.x,g.y,g.w,g.t,g.i; q=1-t-w*i*i; A=Aab(g,t/q,1/q); return (1-y*i+y*(1-y)*A)/(1-x-y*i-w*A)
@cl('1324 2413')
def _(g): x,y,w,t=g.x,g.y,g.w,g.t; A=t+(1-t)*g.N**2; return (1+x+(1-x)*(g.J-1)**2+y*(1-y)*A)/(1-w*A)
@cl('1243 2413')
def _(g): x,y,w,t,d,e=g.x,g.y,g.w,g.t,g.d,g.e; A=Aab(g,t+d*g.N+(t-d)*g.i,1/(1-t)); return (1-x*e+(1-x)*e*(g.J-1)+y*(1-y)*A)/(1-x-w*A)
@cl('1234 2413')
def _(g):
    x,y,w,t,d,e=g.x,g.y,g.w,g.t,g.d,g.e; A2=t+d*d; P2=A2/(1-w*A2); F2=(1+x+e*e+y*(1-y)*A2)/(1-w*A2); A=t+d*P2+(P2-A2+t-d)*d
    return (1+x+2*e*(F2-1)-e**2-e**3+y*(1-y)*A)/(1-w*A)

# ---------- Theorem 5.2, second part, and {1234,4231} ----------
B1_ = lambda g: (1+g.y*g.i+g.w*g.t*g.k)/(1-g.x)
@cl('2341 2431')
def _(g): x,y,w,t,d,i,e,h,k,kh,L,Lh,Nn,J,Phi=A_(g); A=t*(1+d); B=(1+x*(1+e)+y*(1-y)*A)/(1-w*A); return 1/(1-(x+Phi(A,B)+w*t*d*e))
@cl('2341 3421')
def _(g): x,y,w,t,d,i,e,h,k,kh,L,Lh,Nn,J,Phi=A_(g); return 1/(1-(x+y*(t+t*t)+w*t*(e+e*e)+2*w*t*t*e+y**3*t*t*e*e))
@cl('2341 4231')
def _(g): x,y,w,t,d,i,e,h,k,kh,L,Lh,Nn,J,Phi=A_(g); A=t+d*d; return 1/(1-(x+y*A*(1+y*e)+2*w*d*d*e+y**3*d*d*e*e))
@cl('2143 2431')
def _(g): x,y,w,t,d,i,e,h,k,kh,L,Lh,Nn,J,Phi=A_(g); return s143(x+Phi(t*(1+Nn),J)+w*Nn*i*h,x)
@cl('2143 3421')
def _(g): x,y,w,t,d,i,e,h,k,kh,L,Lh,Nn,J,Phi=A_(g); B=1/(1-x)+(e-x)/((1-x)*(1-x)); return s143(x+y*i+w*t*(B-1)+2*w*t*i*h,x)
@cl('2143 4231')
def _(g): x,y,w,t,d,i,e,h,k,kh,L,Lh,Nn,J,Phi=A_(g); P=t*(1-t)/((1-t)*(1-t)-t*w); return s143(x+y*(1-t*w)*P*(1+y*e)+2*w*x*P*i,x)
@cl('1342 2431')
def _(g): x,y,w,t,d,i,e,h,k,kh,L,Lh,Nn,J,Phi=A_(g); return 1+(x+Phi(t*(1+Nn),J)+w*t*Nn*(J-1))*L
@cl('1342 3241')
def _(g): x,y,w,t,d,i,e,h,k,kh,L,Lh,Nn,J,Phi=A_(g); A=t*(1+kh); B=(1+x*(1+k)+y*(1-y)*A)/(1-w*A); return 1+(x+Phi(A,B)+w*i*d*e)*L
@cl('1342 3421')
def _(g): x,y,w,t,d,i,e,h,k,kh,L,Lh,Nn,J,Phi=A_(g); return 1+(x+y*i+w*t*(1+t)*(L-1)+w*t*i*e+y**3*t*t*e*(L-1))*L
@cl('1342 4231')
def _(g): x,y,w,t,d,i,e,h,k,kh,L,Lh,Nn,J,Phi=A_(g); P=t*Lh/(1-t*w*Lh); A=t+(t+t*w*P)*(Lh-1); return 1+(x+y*A*(1+y*e)+2*w*P*d*e+y**3*P*d*e*e)*L
@cl('1324 3421')
def _(g):
    x,y,w,t,d,i,e,h,k,kh,L,Lh,Nn,J,Phi=A_(g); G=x+y*i+w*t*e*(1+k)+2*w*t*i*k+w*i**3+y**3*t*t*k*k+2*y**3*t*i*i*k; B=B1_(g); return 1+G+(1-x)*(B-1)*(B-1)
@cl('1243 3241')
def _(g):
    x,y,w,t,d,i,e,h,k,kh,L,Lh,Nn,J,Phi=A_(g); Rh=i/(1-w*i); R=g.R; A=t*(1+Rh); C=(1+x*R+y*(1-y)*A)/(1-w*A); B=(R-h)/(1-x)
    G=x+Phi(A,C)+w*t*Rh*(R-1)+w*t*i*i+y**3*t*i*i*(R-1); return 1+G+e*(B-1)+(G-e)*h
@cl('1243 3421')
def _(g):
    x,y,w,t,d,i,e,h,k,kh,L,Lh,Nn,J,Phi=A_(g); G=x+y*i+w*t*e*(1+k)+w*t*i*e+w*t*t*k+w*t*i*i+y**3*t*t*e*k+y**3*t*i*i*e; return 1+G+e*(B1_(g)-1)+(G-e)*h
def l1234(g,G,G2): e=g.e; return 1+G+e*(1+G2+e*e-1)+(G2-e)*e
@cl('1234 2431')
def _(g):
    x,y,w,t,d,i,e,h,k,kh,L,Lh,Nn,J,Phi=A_(g); A2=t*(1+d); P2=A2/(1-w*A2); A3=t*(1+P2); J2=(1+x*(1+e)+y*(1-y)*A2)/(1-w*A2); J3=(1+x*J2+y*(1-y)*A3)/(1-w*A3)
    G2=x+Phi(A2,J2)+w*t*d*e; G=x+Phi(A3,J3)+w*t*P2*(J2-1)+w*t*t*d*(1+e)+y**3*t*t*d*(J2-1+e+d)+y**4*t*t*d*d*(J2-1+e); return l1234(g,G,G2)
@cl('1234 3421')
def _(g):
    x,y,w,t,d,i,e,h,k,kh,L,Lh,Nn,J,Phi=A_(g); G2=x+y*(t+t*t)+w*t*(e+e*e)+2*w*t*t*e+y**3*t*t*e*e
    G=x+y*(t+t*t+t**3)+w*t*(e+e*e+e**3)+2*w*t*t*(e+e*e)+2*w*t**3*e+y**3*t*t*(e*e+2*e**3)+w*t**3*(1+e)+y**3*t**3*(2*e+3*e*e)+y**4*t**3*(e*e+e**3); return l1234(g,G,G2)
@cl('1234 4231')
def _(g):
    x,y,w,t,d,i,e,h,k,kh,L,Lh,Nn,J,Phi=A_(g); A2=t+d*d; P2=A2/(1-t*w); A3=t+d*P2+(t+t*w*P2-d)*d; G2=x+y*A2*(1+y*e)+2*w*d*d*e+y**3*d*d*e*e
    G=x+y*A3*(1+y*e)+(2*w*e+y**3*e*e)*(2*d*P2-d*d)+w*d**3*(1+e)+y**3*d**3*(4*e+3*e*e+4*d)+y**4*d**3*(3*e*e+e**3+16*d*e)+y**5*d**4*(14*e*e+d)+y**6*d**4*(2*e**3+4*d*e)+3*y**7*d**5*e*e
    return l1234(g,G,G2)

# ---------- Theorems 5.3 and 6.10 ----------
def rat5(g): x,y=g.x,g.y; return (1+x-x*y)*(1-x*y+x*x-x*x*y)/(1-2*x*y-x*x*y+x*x*y*y-x**3*y+x**3*y*y)
F['1234 1432']=rat5; F['1234 2143']=rat5
@cl('1432 2341')
def _(g): x,y=g.x,g.y; return (1-2*x*y-x**2*y*(1-y)+2*x**3*y**2+x**4*y**2*(1-y)+x**5*y**2*(3-y)+x**6*y**2*(1-y)-x**7*y**3)/((1-x*y)*(1-x*y-x**2*y)*(1-x-x**2*y-x**4*y))
@cl('2143 2341')
def _(g): x,y=g.x,g.y; return (1-x-2*x*y+x**2*y*(2+y)+x**3*y*(1-y)+x**4*y*(1-y)+x**5*y**2)/((1-x)**2*(1-x*y)*(1-x*y-x**2*y))
@cl('1342 3214')
def _(g):
    x,y,w,t,d,i,e,h=g.x,g.y,g.w,g.t,g.d,g.i,g.e,g.h; m=1-w*d*i*(1+w*d)
    A=t+d*(t+w*i**2+2*y**3*t**2*i**2)/(1-t-w*t**2)+w*d**2*i**2*(2*y+w*d+w*i+w**2*d*i)/m
    B=1+x+e*(x+y*i)/(1-x-x**2*y)+w*d*i*(e*(1+y*i+y*w*d*i)+h*(1+y*e)*(1+y*d))/m; return (B+y*(1-y)*A)/(1-w*A)
@cl('1342 2143')
def _(g):
    x,y=g.x,g.y; a=x**2*(1-x**2+2*x**4*y**3-x**4*y**4); c=(1-x**2)*(1-x**2*y**2); b=1-2*x**2*y**2+x**4*(y**4+2*y**2-1)+2*x**6*y**3*(1-y); p=(b-sq(b*b-4*a*c))/(2*a)
    return (y+x-x*y**2-x**2*y**3+x**3*(y**4+y**2+y-1)+2*x**4*y**2+2*x**5*y**3*(1-y)-x*(1-x+x*y)*(1+x-x**2*y**2)*p)/(y*(1-x-x*y-x**2-x**2*y**2+x**3*(1+y+y**2+y**3)-2*x**5*y**3))
@cl('1342 1432')
def _(g):
    x,y,w,t=g.x,g.y,g.w,g.t; p=fix(lambda p:1+t*w*p+(p-1)*(t*p*p-t*t*(1-y)**2*p*(p-1)))
    return (p+y-1)*(1-t*p*p+t*(1-y)*p*(1-x+x*p))/(y*(1-x*p-t*y*p-2*t*p*(p-1)+x*t*(1-y)*p*(p-1)))
@cl('1243 2431')
def _(g):
    x,y,w,t,i,h,e,Nn,J=g.x,g.y,g.w,g.t,g.i,g.h,g.e,g.N,g.J; A=t*(1+Nn); th=w*t*(1+i); T1=t*(1-th+t*y*i+w*Nn*(A-t))/(1-th-t)
    G=x+y*(1+x*y*(1+i))*(T1+w*Nn*(A-t))/(1-th)+w*x*Nn*(J-1)+w*t*i*((1+x*y*(1+i))/(1-th)-1/(1-x*y)); return 1+G+e*(J-1)+(G-e)*h
@cl('1324 2431')
def _(g):
    x,y,w,t,i,J=g.x,g.y,g.w,g.t,g.i,g.J; A=t*(1+g.N); th=w*(1+i)*A; xi=y+w*x*(1+i)*J; T2=t*(1-th+y*i*A)/(1-th-t)
    G=x+xi*T2/(1-th)+y*i*A*(xi/(1-th)-(y+w*x*J)/(1-w*A)); return 1+G+(J-1)*(x+g.Phi(i,g.R))

# ---------- Theorem 5.4(a)-(c) and Theorem 6.4 ----------
def Ueq(g,Z):
    y=g.y; z2=g.t*g.w; be=g.w*(1+z2)+(2*y-1)*z2*Z; return (be-sq(be*be-4*g.w*z2*(y+Z)**2))/(2*y*z2*(y+Z))
def DE(g,Z,C):
    x,y,w,t=g.x,g.y,g.w,g.t; z=x*y; U=Ueq(g,Z); q=y*U-y+1
    return t*Z*q/(w*(1+Z)*(1-z*z*U))-Z*g.d/w, x*q/(y*(1+Z)*(1-z*U))*(C+z*z*Z*U/(y*(1-z*z*U)))-C*g.e/y
def K0(g): return g.A0,g.K,g.K-1-g.e*g.e
@cl('1342 2341')
def _(g): return 1+K0(g)[2]*g.L
def J2B(g): J2=g.lin(1+g.x*(1+g.e),g.t*(1+g.d)); return (J2-g.x*(1+g.e))/(1-g.x)
@cl('1234 2341')
def _(g): A0,K,Ko=K0(g); G=Ko+g.y**4*g.d**2*g.e**3; return 1+G+g.e*(K-1)+(Ko-g.e)*g.e
@cl('1243 2341')
def _(g): A0,K,Ko=K0(g); G=Ko+g.x*g.y**4*g.d**2*g.e**2; return 1+G+g.e*(J2B(g)-1)+(G-g.e)*g.h
@cl('1324 2341')
def _(g): A0,K,Ko=K0(g); G=Ko+g.x*g.y**4*g.d**2*g.e**2; B=J2B(g); return 1+G+(1-g.x)*(B-1)*(B-1)
def nine(g,Z,C,Sh,Ss): D,E_=DE(g,Z,C); A=g.t+Sh+D; return g.lin(1+g.x+Ss+E_,A)
@cl('1342 2314')
def _(g): return nine(g,g.w*g.d,g.y*g.e,g.Lh-1-g.d,g.L-1-g.e)
@cl('1234 1342')
def _(g): A0,K,Ko=K0(g); P=g.P0; d,e=g.d,g.e; return nine(g,g.w*P,g.y*(K-1),d*(d+d*d)+(P-d*d-d)*d,e*(e+e*e)+(Ko-e)*e)
@cl('1324 1342')
def _(g): return nine(g,g.w*g.N,g.y*(g.J-1),g.N*g.d,(g.J-1)*g.e)
@cl('1342 2134')
def _(g): A1=g.t*(1+g.kh); P1=A1/(1-g.w*A1); B1=g.lin(1+g.x*(1+g.k),A1); return nine(g,g.w*P1,g.y*(B1-1),P1*g.d,(B1-1)*g.e)
@cl('1243 1342')
def _(g):
    x,y,w,t,d,i,e,h,k,kh,L,Lh,Nn,J,Phi=A_(g); z=x*y; U=g.U0
    a=t*(1+t*y-t*w)*(y*U-y+1); c=1+t*y*(1-y)*U; b=1+t-t*y-t*w+t*t*y*(1-y)**2+t*y*(2-y+t*y*(1-y)**2)*U
    p=(b-sq(b*b-4*a*c))/(2*a); Z=w*d
    q=(1+Z)*(y+p-1)/(y*U-y+1)-(p-1-Z); s=x*x*y*U/(1-z*U)*(y*e+x*Z/(1-t*w*U))
    return 1+((p-1+z*p)*q+p*(y+p-1)*s)/(y*(q-x*(y+Z)*p))
# ---------- Theorem 5.4(d)-(j) ----------
def G2431(g): return g.x+g.y*g.t*(1+g.x*g.y*g.La*g.J)/(1-g.t*g.nu-g.w*g.La*g.t*(1+g.N))
@cl('2431 4231')
def _(g): return 1/(1-g.x-g.P/(1-g.x*g.y*g.La))
@cl('2431 3421')
def _(g): return 1/(1-g.x-g.P*(1+g.y*g.k))
@cl('2431 3241')
def _(g): return 1/(1-g.x-g.P-g.w*g.i*(g.R-1))
@cl('2431 3214')
def _(g):
    x,y,w,t,i,h=g.x,g.y,g.w,g.t,g.i,g.h; A1=t*(1+i+w*i*i/(1-t)); B1=1/(1-w*A1)*(1+x*(1+h+y*i/(1-x))+y*(1-y)*A1); return 1+g.M*(x+g.P+g.Phi(A1,B1)-y*i+w*i*i*h)
@cl('1432 2431')
def _(g): return 1+G2431(g)*g.M
@cl('1432 4231')
def _(g):
    x,y,w,t,i,La=g.x,g.y,g.w,g.t,g.i,g.La; Q=t/(1-t-w*t-w*t*i); Ps=(t*La+w*t*t*La**3*Q)/(1-w*t*La*La); return 1+(x+y*Ps*(1+x*y*La)+w*x*t*La*La*Q)*g.M
F['3421 4231']=F['2431 4231']
@cl('1432 3421')
def _(g): x,y,e,P=g.x,g.y,g.e,g.P; return 1+(x+P*(1+y*e/(1-x-x*x*y)+y*g.i*g.h))*g.M

# ---------- Remark 5.7: one pattern ----------
@cl('2341')
def _(g): return 1/(1-K0(g)[2]-g.w**2*g.d**2*g.e**3)
@cl('2431')
def _(g): return 1/(1-G2431(g))

# ---------- Theorem 5.5: {1432,3214} ----------
@cl('1432 3214')
def _(e):
    y,w,i,t=e.y,e.w,e.i,e.t; D=1-y*i*(1+i)-w*i*i*(1-i)-w*w*i*i*i*i*i; Q=w*i*i*i-2*y*i-2+2*(1-w*i*i)*(1-y*i*i)/D
    C=e.nu/(1+(y-1)*t)-1+w*w*i*i*i*i*i*i*i+w*i*i*(1+2*i)-2*w*i*i*(1+i)*(1+i)/(1-y*i*i)+2*w*i*i*i*(1+i)/D
    return (e.M-y*i+e.h*Q+y*(1-y)*C)/(1-w*C)
# ---------- Theorem 5.6: {1432,2143} ----------
@cl('1432 2143')
def _(e):
    x,y,w,t=e.x,e.y,e.w,e.t; g=(1-t)*(1+(y-1)*t); h=(1+(y-1)*t*t)*(2-(y*y-y+2)*t); k=1-w*t-(w-2*y+2)*t*t+2*w*t**3+(1-y)**2*(1+w)*t**4
    root=x*x*sq((h*h-4*g*k)/x**4); T=lambda a: S(a.c[:N0+9]) ; L=[]
    for z in ((h+root)/(2*g),(h-root)/(2*g)): L.append(fix(lambda l:(1+t*l*l)/z))
    L.append(fix(lambda l:(t*(1-t)*l*l+1-t)/(1+(w-1)*t*t)))
    mu=(1+(y-1)*t)/(1-t); G=lambda u:x*u/(1-x*u)+x*y*t*u/((1-x)*(1-x*u)*(1-t*u)); D=[]
    for l in L:
        q=1-t*l; m=t*w/q; R=t*w*(1+(y-1)*t*l)/q; d=y*t*t*l*R/((1-t)*q-y*t*t*l); a=t/q*((1-y)*d/(1-t)-y*l*m); b=R/((1+(y-1)*t)*q); c=t*y*d/((1-t)*q)
        D.append((l,m,R,[Lau(b*l)/Lau(l-mu),Lau(c*l)/Lau(l-1),Lau(a*l)/Lau(l-1)+Lau(c*l*l)/(Lau(l-1)*Lau(l-1))]))
    M=[[d[3][i] for d in D] for i in range(3)]; rhs=[Lau(S1(0)),Lau(S1(0)),Lau(S1(1))/Lau(t*w)]
    det=lambda M:M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0])
    d0=det(M); tot=Lau(S1(1))
    for i in range(3): s=det([[rhs[a] if b==i else M[a][b] for b in range(3)] for a in range(3)])/d0; tot=tot+s*Lau(t*y*D[i][1]*D[i][0]+D[i][2]*G(D[i][0]))
    return tot.series()
class Lau:
    """Laurent series x^v * a, with a.c[0] != 0; p = number of correct coefficients of a"""
    def __init__(s,a,v=0,p=None):
        p=N+1 if p is None else p; k=next((i for i in range(p) if a.c[i]),p); s.a=S(a.c[k:]); s.v=v+k; s.p=p-k
    def __mul__(a,b): return Lau(a.a*b.a,a.v+b.v,min(a.p,b.p))
    def __truediv__(a,b): return Lau(a.a*b.a.inv(),a.v-b.v,min(a.p,b.p))
    def __add__(a,b):
        if a.v>b.v: a,b=b,a
        k=b.v-a.v; return Lau(a.a+S([0]*k+b.a.c),a.v,min(a.p,b.p+k))
    def __sub__(a,b): return a+Lau(-b.a,b.v,b.p)
    def series(s): assert s.v>=0 and s.v+s.p>N0; return S([0]*s.v+s.a.c)
# ---------- Theorem 6.5: {1243,2143} ----------
@cl('1243 2143')
def _(e):
    x,y=e.x,e.y; g=x*x*y+x*y+x-1; f4=x*y**2*g*g; f3=y*(x*x*y-3*x*y+x+1)*g*g; f2=-y*g*(x**4*y*(2*y-1)-x**3*(y-1)**2-3*x*x*y*(y+1)+2*x*(3*y-1)-3)
    f1=g*(x**4*y*y*(y-1)-x*x*(y**3+3*y*y-y-1)+2*x*(2*y*y-y+1)-3*y+1); f0=x**4*y*y*(y-1)-x*x*(y+1)*(y*y-1)+2*x*(y*y+1)-y+1; v=S1(1)
    for _ in range(6): v=v-(((f4*v+f3)*v+f2)*v+f1)*v/(((4*f4*v+3*f3)*v+2*f2)*v+f1)-f0/(((4*f4*v+3*f3)*v+2*f2)*v+f1)
    return v

# ---------- formulas for y = 1 only: Theorems 5.3, 6.10, 5.4(k),(l), 6.6, 6.9, Section 7 ----------
LEN={}
def s16(x): return (1-x)*Fr(1,2)+(1+x)*Fr(1,2)*sq((1+2*x-x*x)/(1-2*x-x*x))
for n_ in ('1234 1243','1243 1324'): LEN[n_]=s16
def c511(x):   # Section 7
    t=x*x; c=(1-sq(1-4*t))/(2*t); q=1-t+t*c; p=(q-sq(q*q-4*t*c))/(2*t*c)
    return (2*(1-x)**3-x**3*c-x*(2-4*x+x*x)*p+x**3*(1-x)*c*p)/((1-2*x)*(2-6*x+4*x*x-x**3))
COR={n_:c511 for n_ in ('1234 1342','1243 1342','1324 1342')}; COR['1243 2143']=s16
LEN['1243 2134']=lambda x:(2-3*x-8*x**2+13*x**3-2*x**4+x*(1-3*x*x)*sq(1-4*x*x))/(2*(1-2*x)*(1-4*x*x-x**4))
LEN['1324 2143']=lambda x:((1-x)*(1-6*x**2+8*x**4+4*x**5)-x**3*(1-2*x*x)*(1-sq(1-4*x*x)))/((1-2*x)*(1-6*x**2+8*x**4-4*x**6))
LEN['1243 3214']=lambda x:(1+x-5*x**2-3*x**3+11*x**4+5*x**5-14*x**6-6*x**7+7*x**8+3*x**9-2*x**10)/(1-7*x**2+17*x**4-22*x**6+13*x**8-4*x**10)
LEN['1243 4231']=lambda x:(1-2*x-5*x**2+13*x**3+6*x**4-29*x**5+5*x**6+25*x**7-12*x**8-7*x**9+4*x**10)/((1-x)**2*(1-x-x**2)*(1-2*x**2)**3)
LEN['1324 4231']=lambda x:(1-7*x**2+2*x**3+18*x**4-8*x**5-20*x**6+8*x**7+6*x**8-2*x**9)/((1-x)*(1-2*x**2)**2*(1-4*x**2+2*x**4))
def f73(x):   # Theorem 6.9: {1243,1432}; everything is a power series in s, x=s/(1+s^2)
    s=S([0,1]); q=s*s; a=S1(0)
    for _ in range(N): a=-(q*q+q*a*a)/(1-2*q-2*q*q+q*q*q)
    f=lambda Z:s*(1-Z/q)*(1-q*Z)/((1-s)*(1-s)*(1+Z/s)*(1+s*Z)); g=lambda Z:Z*(1-q)*(1-q*q)/(q*q*(1-Z)*(1-Z/q))
    def TH(Z):
        T=S1(0); H=S1(1)
        while any(Z.c[:N-4]): G=g(Z); H=H*(1+G); T=T+G*f(Z)/H; Z=Z*q*q
        return T,H
    T1,H1=TH(q*q); T2,H2=TH(a*q*q); F_=1+T1+H2/H1*(f(a)-T2)
    # change of variable: coefficients in x of F_(s)
    c=[]; X=s/(1+q); P=S1(1); cur=F_
    for n in range(N0+1): k=cur.c[n]; c.append(k); cur=cur-k*P; P=P*X
    return S(c)
LEN['1243 1432']=f73

if __name__ == '__main__':
    good = True; ys = (1, 2, 3, 5)
    envs = {v: env(v) for v in ys}
    for name, f in F.items():
        T = table(name.split())
        ok = all(f(envs[v]).c[n] == sum(c * Fr(v) ** k for k, c in T[n].items()) for v in ys for n in range(N0 + 1)); good &= ok
        print(name, 'length and descents:', 'ok' if ok else 'FAILED', flush=True)
    for name, f in LEN.items():
        T = table(name.split()); s = f(S([0, 1])); ok = all(s.c[n] == sum(T[n].values()) for n in range(N0 + 1)); good &= ok
        print(name, 'length only:', 'ok' if ok else 'FAILED', flush=True)
    for name, f in COR.items():
        T = table(name.split()); s = f(S([0, 1])); ok = all(s.c[n] == sum(T[n].values()) for n in range(N0 + 1)); good &= ok
        print(name, 'closed form for y=1:', 'ok' if ok else 'FAILED', flush=True)
    print(len(F) + len(LEN), 'classes (two of them with one pattern) checked up to length', N0, '- all ok' if good else '- FAILURES'); sys.exit(not good)
