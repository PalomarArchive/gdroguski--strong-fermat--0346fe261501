"""Finite arithmetic underlying Sections 4 through 7 of the paper. Python 3.10+, standard library."""
from fractions import Fraction as Q
from math import comb, factorial
from itertools import permutations

if not __debug__:
    raise SystemExit("Use assertions")


def add(a, b):
    return [x+y for x, y in zip(a, b)]


def sub(a, b):
    return [x-y for x, y in zip(a, b)]


def product(a, b):
    return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(len(a))]


def scale(a, x):
    return [v*x for v in a]


def det(M):
    n = len(M)
    value = 0
    for v in permutations(range(n)):
        term = (-1)**sum(v[i] > v[j] for i in range(n) for j in range(i+1, n))
        for i, t in enumerate(v):
            term *= M[i][t]
        value += term
    return value


def pencil(c, a, b, r):
    # For L_s=1/(c-z^s), clear denominators of k=(L_b-L_r)/(L_a-L_r).
    # All Laurent monomials fit in the coefficient array after offset.
    def z(i):
        assert 0 <= i < 24
        return [int(i == j) for j in range(24)]
    def linear(m, n):
        return sub(z(m+3), z(n+3))
    def den(i):
        return sub(scale(z(3), c), z(i+3))
    q = add(z(0), add(z(1), z(2)))
    assert product(q, product(linear(b,r), den(a))) == product(
        z(1), product(linear(a,r), den(b)))


def log1(r):
    n = len(r)
    assert r[0] == 1
    u, v, ans = [0]+r[1:], [1]+[0]*(n-1), [0]*n
    for i in range(1, n):
        v = product(u, v)
        ans = add(ans, scale(v, Q((-1)**(i-1), i)))
    return ans


def residue(a, p):
    b = Q(a)
    return b.numerator * pow(b.denominator, -1, p) % p


def check(p):
    e, g = p-1, (p-1)//2
    assert (Q(4,3)**g*Q(factorial(e),e**e))**2 * p**(p-2) < (2 if p == 5 else 5)**2
    if p == 7:
        assert [next(n for n in range(1,p) if pow(b,n,p)==1) for b in [2,3]] == [3,6]
    def expo(a):
        return [Q(a**j, factorial(j)) for j in range(e)]
    unit_rows = []
    for a in range(2, g+1):
        wa = [sum(expo(i)[j] for i in range(a))/a for j in range(e)]
        L = log1(wa)
        assert L[1] == Q(a-1,2) and L[2] == Q(a*a-1,24)
        if p == 7:
            assert L[4] == -Q(a**4-1,2880)
        assert not any(L[3::2])
        unit_rows.append([residue(u,p) for u in L[2::2]])
    assert det(unit_rows) % p
    for t in range(2,p):
        u = [Q(1)]+[v/(1-t) for v in expo(1)[1:]]
        assert log1(u)[3] == -Q(t*(t+1),6*(t-1)**3)
    # Truncated hyperbolic tangent for the UNIT pencil.
    tan = [Q(0), Q(1), Q(0), -Q(1,3)]
    if p == 7:
        tan += [Q(0), Q(2,15)]
    one = expo(0)
    assert product(tan, add(expo(2), one)) == sub(expo(2), one)
    for n in range(1,p+1):
        S = sum(comb(n,k)*(-1)**(n-k)*(p*int(k%p==0)-1) for k in range(n+1))
        assert S == (0 if n==p else p*(-1)**n)
    for off in range(g):
        a,b,r = 1+off,2+off,3+off
        assert r < p
        assert sub(expo(r), expo(b)) == product(expo(1),sub(expo(b),expo(a)))
    dets = []
    for exps in [range(0,2*g,2), range(0,-2*g,-2), range(0,-g,-1)]:
        d=det([[pow(i,j,p) for i in range(1,g+1)] for j in exps]) % p
        assert d != 0
        dets.append(d)
    # The paper keeps the row factors (-1)^j and (-1/3)^j.
    # In a g x g matrix their product uses the exponent 0+...+(g-1).
    m = g*(g-1)//2
    factors = [-1, -pow(3,-1,p), 1]
    paper = [d*pow(c,m,p) % p for d,c in zip(dets,factors)]
    assert paper == {5: [2,4,2], 7: [6,6,5]}[p]
    print(f"p={p}, unit matrix det={det(unit_rows)%p}, paper RAM/UNIT/ZERO determinants={paper}")


pencil(1,1,2,4)
pencil(-1,1,-1,-2)
for prime in [5,7]:
    check(prime)
print("PASS")
